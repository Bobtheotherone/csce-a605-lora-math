/-!
# A term model for  x = y*(y*((((x*(x*z))*y)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A6fbbed620b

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

/-- rule 1:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c4_intro (X0 X1 : Tr) : c4 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (r (r a)))) else if c3 a b then (l (l (l (l (r a))))) else if c4 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node X0 (node (node X1 X1) X2)) X0) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) : op (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) = X2 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (h2 : ¬ c2 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) : op (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 : Tr) (h1 : ¬ c1 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (h2 : ¬ c2 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (h3 : ¬ c3 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) : op (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) = (node (node X0 X0) X1) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1)] <;> rfl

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
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref5 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref7 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref8 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref10 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref11 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref12 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref13 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0))) (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref14 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0))) (node (node (node (node v1 v1) v0) (node (node v0 v0) v2)) (node (node v1 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v3 v3) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := e11.1
  subst e12
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref25 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref26 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref28 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref29 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v4 v4) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref30 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref31 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref32 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := e14.2
  subst e17
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref33 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v4 v4) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref38 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref40 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref41 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref43 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref44 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref45 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref46 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref47 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref48 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref49 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref51 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref52 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref53 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref55 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref56 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e2.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref57 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref58 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref59 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref60 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref61 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref67 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref68 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref69 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref70 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref71 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref72 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref73 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node v4 v4) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := e7.2
  subst e10
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node v5 v5) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref78 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref79 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref80 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref81 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.2
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref82 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref83 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref84 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref85 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node v5 v5) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref87 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref89 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref91 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref92 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref93 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref94 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref95 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref96 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref97 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node v5 v5) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref100 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref101 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v3 v3) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref102 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref103 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref104 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref105 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref106 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref107 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref108 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v3 v3) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref116 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e2.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref117 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref118 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref119 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref120 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e3.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref122 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref123 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref124 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref125 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref126 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref127 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref128 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref129 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref130 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref131 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref132 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.2).symm
  subst e17
  have e18 := (e15.2).symm
  subst e18
  have e19 := e13.2
  subst e19
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref133 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node v4 v4) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref134 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref135 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref136 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref137 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref139 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref140 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref141 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.2
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref142 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref143 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref144 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref145 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node v5 v5) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref146 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref147 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref148 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref149 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref151 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref152 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref153 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref154 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref155 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref156 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref157 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node v5 v5) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref158 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref159 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref160 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref161 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref163 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref164 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref165 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref166 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref167 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref168 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref169 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref172 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref173 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref175 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref176 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := e12.2
  subst e15
  have e16 := Tr.node.inj e2.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref177 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref178 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref179 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref180 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e13.2
  subst e16
  have e17 := Tr.node.inj e3.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref181 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref182 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref183 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref184 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref185 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref186 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref187 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref188 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref189 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref190 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref191 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref192 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref193 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref194 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))))) (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref195 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))))) (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref196 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))))) (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref197 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))))) (node v0 (node (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3)))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v3))))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref198 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref199 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref200 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref201 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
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
  have e8 := Tr.node.inj e5.2
  have e9 := e8.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref202 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref203 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref204 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref205 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))))) (node v1 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))))) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref206 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref207 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref208 (v0 v1 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref209 (v0 v1 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref210 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref211 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref212 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref213 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref214 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref215 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref216 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref217 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref218 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref219 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref220 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref221 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref222 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref223 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref224 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref225 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref226 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref227 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref228 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref229 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref230 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref231 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref232 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref233 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref234 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref235 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref236 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e2.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref237 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref238 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref239 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref240 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e3.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref241 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref242 (v0 v1 : Tr) : ¬ c1 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref243 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref244 (v0 v1 : Tr) : ¬ c3 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref245 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref246 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref247 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref248 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref249 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref250 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref251 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref252 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref253 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref254 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v1 v1) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref255 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref256 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref257 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref258 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref259 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref260 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref261 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref262 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.2
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref263 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref264 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref265 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref266 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref267 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref268 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref269 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref270 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref271 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref272 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref273 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := (e14.1).symm
  subst e15
  have e16 := e13.2
  subst e16
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref274 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref275 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref276 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref277 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref278 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref279 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref280 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref281 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref282 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref283 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref284 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := (e8.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref285 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref286 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref287 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref288 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref289 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref290 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref291 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref292 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref293 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref294 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref295 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref296 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref297 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e2.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref298 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref299 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node v2 v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref300 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node v2 v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref301 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node v2 v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref302 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node v2 v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref303 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref304 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref305 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref306 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref307 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref308 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref309 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref310 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref311 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4)) (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref312 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4)) (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref313 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4)) (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref314 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) (node (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) v4)) (node (node (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3))))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref315 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref316 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref317 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref318 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref319 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref320 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref321 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref322 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref323 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1)) (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref324 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1)) (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref325 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1)) (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref326 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node (node (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))) (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) v1)) (node v0 (node v0 (node (node v1 v1) (node (node v0 v0) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref327 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref328 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node v1 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref329 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 (node v1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref330 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 (node v1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref331 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 (node v1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref332 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v4 (node v1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref333 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref334 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref335 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e2.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref336 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref337 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref338 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref339 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e3.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref340 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v0 (node v2 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref341 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref342 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref343 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref344 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref345 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref346 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref347 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref348 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref349 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref350 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref351 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref352 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 v4) v5)) (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref353 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref354 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref355 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref356 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref357 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref358 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref359 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref360 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref361 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref362 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref363 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref364 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref365 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref366 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref367 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref368 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref369 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v4 (node v0 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref370 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref371 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref372 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := (e7.2).symm
  subst e10
  have e11 := e4.2
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := e12.2
  subst e15
  have e16 := Tr.node.inj e2.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref373 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref374 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref375 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref376 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e13.2
  subst e16
  have e17 := Tr.node.inj e3.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref377 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v0 (node v1 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref378 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := (e1.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref379 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref380 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref381 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref382 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref383 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref384 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref385 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref386 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref387 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref388 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref389 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref390 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e6.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref391 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := (e3.2).symm
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref392 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref393 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref394 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref395 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref396 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v2 (node (node (node v0 v0) v1) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref397 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref398 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref399 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e2.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref400 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref401 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref402 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := Tr.node.inj e7.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref403 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e3.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref404 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 v1) v2) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref405 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref406 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref407 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref408 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2)) (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref409 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2)) (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref410 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2)) (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref411 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) (node (node v1 v1) v2)) (node (node (node (node v0 v1) v1) (node (node v2 v2) v3)) (node (node v0 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref412 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref413 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref414 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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

theorem ref415 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref416 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref417 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref418 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref419 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref420 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref421 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v2) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref422 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref423 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref424 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref425 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref426 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref427 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref428 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj e2.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref429 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref430 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref431 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref432 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref433 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node v2 v1) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_l (nf_l (nf_r (nf_l hv0))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 p1004 p1005 p1006 p1007 hc1]
    exact (nf_l (nf_l (nf_r (nf_r hv0))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1008 p1009 p1010 p1011 hc1 hc2]
    exact (nf_l (nf_l (nf_l (nf_l (nf_r hv0)))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 hc1 hc2 hc3]
    exact (nf_mk (nf_mk (nf_l hv0) (nf_l hv0) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c4 (nf_l (nf_l (nf_l (nf_r (nf_r hv0))))))) (nf_r (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r hv0))))))
  rw [op_free hc1 hc2 hc3 hc4]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op (op v2 v0) v0)))) v1) v1) := by
  have hn9 := ref1 v0
  have hn10 := ref2 v0
  have hn11 := ref3 v0
  have hn12 := ref4 v0
  rw [op_free hn9 hn10 hn11 hn12]
  by_cases hm13 : c1 v2 v0
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v0 p1015 p1016]
    by_cases hm18 : c1 p1015 v0
    · obtain ⟨p1017, p1018, p1019, ea19, eb20⟩ := c1_elim hm18
      have e21 := (ea19).symm
      subst e21
      have e22 := eb20
      subst e22
      rw [op_c1 v0 p1018 p1019]
      by_cases hm23 : c1 v1 p1018
      · obtain ⟨p1020, p1021, p1022, ea24, eb25⟩ := c1_elim hm23
        have e26 := (ea24).symm
        subst e26
        have e27 := eb25
        subst e27
        rw [op_c1 p1018 p1021 p1022]
        have hn28 := ref5 v0 p1021
        have hn29 := ref6 v0 p1021
        have hn30 := ref7 v0 p1021
        have hn31 := ref8 v0 p1021
        rw [op_free hn28 hn29 hn30 hn31]
        by_cases hm32 : c1 (node (node p1018 (node (node p1021 p1021) p1022)) p1018) (node (node v0 v0) p1021)
        · obtain ⟨p1023, p1024, p1025, ea33, eb34⟩ := c1_elim hm32
          have e35 := Tr.node.inj ea33
          have e36 := Tr.node.inj e35.1
          have e37 := e36.1
          subst e37
          have e38 := Tr.node.inj e36.2
          have e39 := Tr.node.inj e38.1
          have e40 := e39.1
          subst e40
          have e41 := e38.2
          subst e41
          have e42 := eb34
          subst e42
          rw [op_c1 (node (node v0 v0) p1021) p1021 p1022]
          have hn43 := ref9 p1021 v0 p1022
          have hn44 := ref10 p1021 v0 p1022
          have hn45 := ref11 p1021 v0 p1022
          have hn46 := ref12 p1021 v0 p1022
          rw [op_free hn43 hn44 hn45 hn46]
          have hn47 := ref13 p1021 v0 p1022
          have hn48 := ref14 p1021 v0 p1022
          rw [op_c3 p1021 v0 p1021 p1022 hn47 hn48]
        have hn49 := ref15 p1018 p1021 p1022 v0
        have hn50 := ref16 p1018 p1021 p1022 v0
        have hn51 := ref17 p1018 p1021 p1022 v0
        rw [op_free hm32 hn49 hn50 hn51]
        have hn52 := ref18 p1018 p1021 p1022 v0
        have hn53 := ref19 p1018 p1021 p1022 v0
        have hn54 := ref20 p1018 p1021 p1022 v0
        have hn55 := ref21 p1018 p1021 p1022 v0
        rw [op_free hn52 hn53 hn54 hn55]
        rw [op_c1 (node (node p1018 (node (node p1021 p1021) p1022)) p1018) v0 p1021]
      by_cases hm56 : c2 v1 p1018
      · obtain ⟨p1026, p1027, p1028, p1029, ea57, eb58⟩ := c2_elim hm56
        have e59 := (ea57).symm
        subst e59
        have e60 := (eb58).symm
        subst e60
        rw [op_c2 p1026 p1027 p1028 p1029 hm23]
        have hn61 := ref5 v0 p1028
        have hn62 := ref6 v0 p1028
        have hn63 := ref7 v0 p1028
        have hn64 := ref8 v0 p1028
        rw [op_free hn61 hn62 hn63 hn64]
        have hn65 := ref22 p1026 p1027 p1028 p1029 v0
        have hn66 := ref23 p1026 p1027 p1028 p1029 v0
        have hn67 := ref24 p1026 p1027 p1028 p1029 v0
        have hn68 := ref25 p1026 p1027 p1028 p1029 v0
        rw [op_free hn65 hn66 hn67 hn68]
        have hn69 := ref26 p1026 p1027 p1028 p1029 v0
        have hn70 := ref27 p1026 p1027 p1028 p1029 v0
        have hn71 := ref28 p1026 p1027 p1028 p1029 v0
        have hn72 := ref29 p1026 p1027 p1028 p1029 v0
        rw [op_free hn69 hn70 hn71 hn72]
        rw [op_c1 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))) v0 p1028]
      by_cases hm73 : c3 v1 p1018
      · obtain ⟨p1030, p1031, p1032, p1033, ea74, eb75⟩ := c3_elim hm73
        have e76 := (ea74).symm
        subst e76
        have e77 := (eb75).symm
        subst e77
        rw [op_c3 p1030 p1031 p1032 p1033 hm23 hm56]
        have hn78 := ref5 v0 p1031
        have hn79 := ref6 v0 p1031
        have hn80 := ref7 v0 p1031
        have hn81 := ref8 v0 p1031
        rw [op_free hn78 hn79 hn80 hn81]
        have hn82 := ref30 p1030 p1031 p1032 p1033 v0
        have hn83 := ref31 p1030 p1031 p1032 p1033 v0
        have hn84 := ref32 p1030 p1031 p1032 p1033 v0
        have hn85 := ref33 p1030 p1031 p1032 p1033 v0
        rw [op_free hn82 hn83 hn84 hn85]
        have hn86 := ref34 p1030 p1031 p1032 p1033 v0
        have hn87 := ref35 p1030 p1031 p1032 p1033 v0
        have hn88 := ref36 p1030 p1031 p1032 p1033 v0
        have hn89 := ref37 p1030 p1031 p1032 p1033 v0
        rw [op_free hn86 hn87 hn88 hn89]
        rw [op_c1 (node p1030 (node (node (node (node p1031 p1031) p1032) (node (node p1030 p1030) p1033)) (node (node p1031 p1031) p1032))) v0 p1031]
      by_cases hm90 : c4 v1 p1018
      · obtain ⟨p1034, p1035, ea91, eb92⟩ := c4_elim hm90
        have e93 := (ea91).symm
        subst e93
        have e94 := (eb92).symm
        subst e94
        rw [op_c4 p1034 p1035 hm23 hm56 hm73]
        have hn95 := ref38 v0 p1034 p1035
        have hn96 := ref39 v0 p1034 p1035
        have hn97 := ref40 v0 p1034 p1035
        have hn98 := ref41 v0 p1034 p1035
        rw [op_free hn95 hn96 hn97 hn98]
        have hn99 := ref42 p1034 p1035 v0
        have hn100 := ref43 p1034 p1035 v0
        have hn101 := ref44 p1034 p1035 v0
        have hn102 := ref45 p1034 p1035 v0
        rw [op_free hn99 hn100 hn101 hn102]
        have hn103 := ref46 p1034 p1035 v0
        have hn104 := ref47 p1034 p1035 v0
        have hn105 := ref48 p1034 p1035 v0
        have hn106 := ref49 p1034 p1035 v0
        rw [op_free hn103 hn104 hn105 hn106]
        rw [op_c1 (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035)))) v0 (node (node p1034 p1034) p1035)]
      rw [op_free hm23 hm56 hm73 hm90]
      have hn107 := ref50 v0 v1 p1018
      have hn108 := ref51 v0 v1 p1018
      have hn109 := ref52 v0 v1 p1018
      have hn110 := ref53 v0 v1 p1018
      rw [op_free hn107 hn108 hn109 hn110]
      have hn111 := ref54 v1 v0 p1018
      have hn112 := ref55 v1 v0 p1018
      have hn113 := ref56 v1 v0 p1018
      have hn114 := ref57 v1 v0 p1018
      rw [op_free hn111 hn112 hn113 hn114]
      have hn115 := ref58 v1 v0 p1018
      have hn116 := ref59 v1 v0 p1018
      have hn117 := ref60 v1 v0 p1018
      have hn118 := ref61 v1 v0 p1018
      rw [op_free hn115 hn116 hn117 hn118]
      rw [op_c1 v1 v0 (node v1 p1018)]
    by_cases hm119 : c2 p1015 v0
    · obtain ⟨p1036, p1037, p1038, p1039, ea120, eb121⟩ := c2_elim hm119
      have e122 := (ea120).symm
      subst e122
      have e123 := (eb121).symm
      subst e123
      rw [op_c2 p1036 p1037 p1038 p1039 hm18]
      by_cases hm124 : c1 v1 p1038
      · obtain ⟨p1040, p1041, p1042, ea125, eb126⟩ := c1_elim hm124
        have e127 := (ea125).symm
        subst e127
        have e128 := eb126
        subst e128
        rw [op_c1 p1038 p1041 p1042]
        have hn129 := ref62 p1037 p1038 p1036 p1039 p1041
        have hn130 := ref63 p1037 p1038 p1036 p1039 p1041
        have hn131 := ref64 p1037 p1038 p1036 p1039 p1041
        have hn132 := ref65 p1037 p1038 p1036 p1039 p1041
        rw [op_free hn129 hn130 hn131 hn132]
        have hn133 := ref66 p1038 p1041 p1042 p1037 p1036 p1039
        have hn134 := ref67 p1038 p1041 p1042 p1037 p1036 p1039
        have hn135 := ref68 p1038 p1041 p1042 p1037 p1036 p1039
        have hn136 := ref69 p1038 p1041 p1042 p1037 p1036 p1039
        rw [op_free hn133 hn134 hn135 hn136]
        have hn137 := ref70 p1038 p1041 p1042 p1037 p1036 p1039
        have hn138 := ref71 p1038 p1041 p1042 p1037 p1036 p1039
        have hn139 := ref72 p1038 p1041 p1042 p1037 p1036 p1039
        have hn140 := ref73 p1038 p1041 p1042 p1037 p1036 p1039
        rw [op_free hn137 hn138 hn139 hn140]
        rw [op_c1 (node (node p1038 (node (node p1041 p1041) p1042)) p1038) (node p1037 (node (node p1038 p1038) (node (node p1036 p1036) (node (node p1037 p1037) p1039)))) p1041]
      by_cases hm141 : c2 v1 p1038
      · obtain ⟨p1043, p1044, p1045, p1046, ea142, eb143⟩ := c2_elim hm141
        have e144 := (ea142).symm
        subst e144
        have e145 := (eb143).symm
        subst e145
        rw [op_c2 p1043 p1044 p1045 p1046 hm124]
        have hn146 := ref74 p1037 p1044 p1045 p1043 p1046 p1036 p1039
        have hn147 := ref75 p1037 p1044 p1045 p1043 p1046 p1036 p1039
        have hn148 := ref76 p1037 p1044 p1045 p1043 p1046 p1036 p1039
        have hn149 := ref77 p1037 p1044 p1045 p1043 p1046 p1036 p1039
        rw [op_free hn146 hn147 hn148 hn149]
        have hn150 := ref78 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn151 := ref79 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn152 := ref80 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn153 := ref81 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        rw [op_free hn150 hn151 hn152 hn153]
        have hn154 := ref82 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn155 := ref83 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn156 := ref84 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        have hn157 := ref85 p1043 p1044 p1045 p1046 p1037 p1036 p1039
        rw [op_free hn154 hn155 hn156 hn157]
        rw [op_c1 (node p1043 (node p1044 (node (node p1045 p1045) (node (node p1043 p1043) (node (node p1044 p1044) p1046))))) (node p1037 (node (node (node p1044 (node (node p1045 p1045) (node (node p1043 p1043) (node (node p1044 p1044) p1046)))) (node p1044 (node (node p1045 p1045) (node (node p1043 p1043) (node (node p1044 p1044) p1046))))) (node (node p1036 p1036) (node (node p1037 p1037) p1039)))) p1045]
      by_cases hm158 : c3 v1 p1038
      · obtain ⟨p1047, p1048, p1049, p1050, ea159, eb160⟩ := c3_elim hm158
        have e161 := (ea159).symm
        subst e161
        have e162 := (eb160).symm
        subst e162
        rw [op_c3 p1047 p1048 p1049 p1050 hm124 hm141]
        have hn163 := ref86 p1037 p1048 p1049 p1047 p1050 p1036 p1039
        have hn164 := ref87 p1037 p1048 p1049 p1047 p1050 p1036 p1039
        have hn165 := ref88 p1037 p1048 p1049 p1047 p1050 p1036 p1039
        have hn166 := ref89 p1037 p1048 p1049 p1047 p1050 p1036 p1039
        rw [op_free hn163 hn164 hn165 hn166]
        have hn167 := ref90 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn168 := ref91 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn169 := ref92 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn170 := ref93 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        rw [op_free hn167 hn168 hn169 hn170]
        have hn171 := ref94 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn172 := ref95 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn173 := ref96 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        have hn174 := ref97 p1047 p1048 p1049 p1050 p1037 p1036 p1039
        rw [op_free hn171 hn172 hn173 hn174]
        rw [op_c1 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049))) (node p1037 (node (node (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049)) (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049))) (node (node p1036 p1036) (node (node p1037 p1037) p1039)))) p1048]
      by_cases hm175 : c4 v1 p1038
      · obtain ⟨p1051, p1052, ea176, eb177⟩ := c4_elim hm175
        have e178 := (ea176).symm
        subst e178
        have e179 := (eb177).symm
        subst e179
        rw [op_c4 p1051 p1052 hm124 hm141 hm158]
        have hn180 := ref98 p1037 p1051 p1052 p1036 p1039
        have hn181 := ref99 p1037 p1051 p1052 p1036 p1039
        have hn182 := ref100 p1037 p1051 p1052 p1036 p1039
        have hn183 := ref101 p1037 p1051 p1052 p1036 p1039
        rw [op_free hn180 hn181 hn182 hn183]
        have hn184 := ref102 p1051 p1052 p1037 p1036 p1039
        have hn185 := ref103 p1051 p1052 p1037 p1036 p1039
        have hn186 := ref104 p1051 p1052 p1037 p1036 p1039
        have hn187 := ref105 p1051 p1052 p1037 p1036 p1039
        rw [op_free hn184 hn185 hn186 hn187]
        have hn188 := ref106 p1051 p1052 p1037 p1036 p1039
        have hn189 := ref107 p1051 p1052 p1037 p1036 p1039
        have hn190 := ref108 p1051 p1052 p1037 p1036 p1039
        have hn191 := ref109 p1051 p1052 p1037 p1036 p1039
        rw [op_free hn188 hn189 hn190 hn191]
        rw [op_c1 (node p1051 (node p1051 (node (node (node (node p1051 p1051) p1052) (node (node p1051 p1051) p1052)) (node (node p1051 p1051) p1052)))) (node p1037 (node (node (node p1051 (node (node (node (node p1051 p1051) p1052) (node (node p1051 p1051) p1052)) (node (node p1051 p1051) p1052))) (node p1051 (node (node (node (node p1051 p1051) p1052) (node (node p1051 p1051) p1052)) (node (node p1051 p1051) p1052)))) (node (node p1036 p1036) (node (node p1037 p1037) p1039)))) (node (node p1051 p1051) p1052)]
      rw [op_free hm124 hm141 hm158 hm175]
      have hn192 := ref110 p1037 p1038 p1036 p1039 v1
      have hn193 := ref111 p1037 p1038 p1036 p1039 v1
      have hn194 := ref112 p1037 p1038 p1036 p1039 v1
      have hn195 := ref113 p1037 p1038 p1036 p1039 v1
      rw [op_free hn192 hn193 hn194 hn195]
      have hn196 := ref114 v1 p1037 p1038 p1036 p1039
      have hn197 := ref115 v1 p1037 p1038 p1036 p1039
      have hn198 := ref116 v1 p1037 p1038 p1036 p1039
      have hn199 := ref117 v1 p1037 p1038 p1036 p1039
      rw [op_free hn196 hn197 hn198 hn199]
      have hn200 := ref118 v1 p1037 p1038 p1036 p1039
      have hn201 := ref119 v1 p1037 p1038 p1036 p1039
      have hn202 := ref120 v1 p1037 p1038 p1036 p1039
      have hn203 := ref121 v1 p1037 p1038 p1036 p1039
      rw [op_free hn200 hn201 hn202 hn203]
      rw [op_c1 v1 (node p1037 (node (node p1038 p1038) (node (node p1036 p1036) (node (node p1037 p1037) p1039)))) (node v1 p1038)]
    by_cases hm204 : c3 p1015 v0
    · obtain ⟨p1053, p1054, p1055, p1056, ea205, eb206⟩ := c3_elim hm204
      have e207 := (ea205).symm
      subst e207
      have e208 := (eb206).symm
      subst e208
      rw [op_c3 p1053 p1054 p1055 p1056 hm18 hm119]
      by_cases hm209 : c1 v1 p1054
      · obtain ⟨p1057, p1058, p1059, ea210, eb211⟩ := c1_elim hm209
        have e212 := (ea210).symm
        subst e212
        have e213 := eb211
        subst e213
        rw [op_c1 p1054 p1058 p1059]
        have hn214 := ref122 p1054 p1055 p1053 p1056 p1058
        have hn215 := ref123 p1054 p1055 p1053 p1056 p1058
        have hn216 := ref124 p1054 p1055 p1053 p1056 p1058
        have hn217 := ref125 p1054 p1055 p1053 p1056 p1058
        rw [op_free hn214 hn215 hn216 hn217]
        have hn218 := ref126 p1054 p1058 p1059 p1055 p1053 p1056
        have hn219 := ref127 p1054 p1058 p1059 p1055 p1053 p1056
        have hn220 := ref128 p1054 p1058 p1059 p1055 p1053 p1056
        have hn221 := ref129 p1054 p1058 p1059 p1055 p1053 p1056
        rw [op_free hn218 hn219 hn220 hn221]
        have hn222 := ref130 p1054 p1058 p1059 p1055 p1053 p1056
        have hn223 := ref131 p1054 p1058 p1059 p1055 p1053 p1056
        have hn224 := ref132 p1054 p1058 p1059 p1055 p1053 p1056
        have hn225 := ref133 p1054 p1058 p1059 p1055 p1053 p1056
        rw [op_free hn222 hn223 hn224 hn225]
        rw [op_c1 (node (node p1054 (node (node p1058 p1058) p1059)) p1054) (node (node (node (node p1054 p1054) p1055) (node (node p1053 p1053) p1056)) (node (node p1054 p1054) p1055)) p1058]
      by_cases hm226 : c2 v1 p1054
      · obtain ⟨p1060, p1061, p1062, p1063, ea227, eb228⟩ := c2_elim hm226
        have e229 := (ea227).symm
        subst e229
        have e230 := (eb228).symm
        subst e230
        rw [op_c2 p1060 p1061 p1062 p1063 hm209]
        have hn231 := ref134 p1061 p1062 p1060 p1063 p1055 p1053 p1056
        have hn232 := ref135 p1061 p1062 p1060 p1063 p1055 p1053 p1056
        have hn233 := ref136 p1061 p1062 p1060 p1063 p1055 p1053 p1056
        have hn234 := ref137 p1061 p1062 p1060 p1063 p1055 p1053 p1056
        rw [op_free hn231 hn232 hn233 hn234]
        have hn235 := ref138 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn236 := ref139 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn237 := ref140 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn238 := ref141 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        rw [op_free hn235 hn236 hn237 hn238]
        have hn239 := ref142 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn240 := ref143 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn241 := ref144 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        have hn242 := ref145 p1060 p1061 p1062 p1063 p1055 p1053 p1056
        rw [op_free hn239 hn240 hn241 hn242]
        rw [op_c1 (node p1060 (node p1061 (node (node p1062 p1062) (node (node p1060 p1060) (node (node p1061 p1061) p1063))))) (node (node (node (node (node p1061 (node (node p1062 p1062) (node (node p1060 p1060) (node (node p1061 p1061) p1063)))) (node p1061 (node (node p1062 p1062) (node (node p1060 p1060) (node (node p1061 p1061) p1063))))) p1055) (node (node p1053 p1053) p1056)) (node (node (node p1061 (node (node p1062 p1062) (node (node p1060 p1060) (node (node p1061 p1061) p1063)))) (node p1061 (node (node p1062 p1062) (node (node p1060 p1060) (node (node p1061 p1061) p1063))))) p1055)) p1062]
      by_cases hm243 : c3 v1 p1054
      · obtain ⟨p1064, p1065, p1066, p1067, ea244, eb245⟩ := c3_elim hm243
        have e246 := (ea244).symm
        subst e246
        have e247 := (eb245).symm
        subst e247
        rw [op_c3 p1064 p1065 p1066 p1067 hm209 hm226]
        have hn248 := ref146 p1065 p1066 p1064 p1067 p1055 p1053 p1056
        have hn249 := ref147 p1065 p1066 p1064 p1067 p1055 p1053 p1056
        have hn250 := ref148 p1065 p1066 p1064 p1067 p1055 p1053 p1056
        have hn251 := ref149 p1065 p1066 p1064 p1067 p1055 p1053 p1056
        rw [op_free hn248 hn249 hn250 hn251]
        have hn252 := ref150 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn253 := ref151 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn254 := ref152 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn255 := ref153 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        rw [op_free hn252 hn253 hn254 hn255]
        have hn256 := ref154 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn257 := ref155 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn258 := ref156 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        have hn259 := ref157 p1064 p1065 p1066 p1067 p1055 p1053 p1056
        rw [op_free hn256 hn257 hn258 hn259]
        rw [op_c1 (node p1064 (node (node (node (node p1065 p1065) p1066) (node (node p1064 p1064) p1067)) (node (node p1065 p1065) p1066))) (node (node (node (node (node (node (node (node p1065 p1065) p1066) (node (node p1064 p1064) p1067)) (node (node p1065 p1065) p1066)) (node (node (node (node p1065 p1065) p1066) (node (node p1064 p1064) p1067)) (node (node p1065 p1065) p1066))) p1055) (node (node p1053 p1053) p1056)) (node (node (node (node (node (node p1065 p1065) p1066) (node (node p1064 p1064) p1067)) (node (node p1065 p1065) p1066)) (node (node (node (node p1065 p1065) p1066) (node (node p1064 p1064) p1067)) (node (node p1065 p1065) p1066))) p1055)) p1065]
      by_cases hm260 : c4 v1 p1054
      · obtain ⟨p1068, p1069, ea261, eb262⟩ := c4_elim hm260
        have e263 := (ea261).symm
        subst e263
        have e264 := (eb262).symm
        subst e264
        rw [op_c4 p1068 p1069 hm209 hm226 hm243]
        have hn265 := ref158 p1068 p1069 p1055 p1053 p1056
        have hn266 := ref159 p1068 p1069 p1055 p1053 p1056
        have hn267 := ref160 p1068 p1069 p1055 p1053 p1056
        have hn268 := ref161 p1068 p1069 p1055 p1053 p1056
        rw [op_free hn265 hn266 hn267 hn268]
        have hn269 := ref162 p1068 p1069 p1055 p1053 p1056
        have hn270 := ref163 p1068 p1069 p1055 p1053 p1056
        have hn271 := ref164 p1068 p1069 p1055 p1053 p1056
        have hn272 := ref165 p1068 p1069 p1055 p1053 p1056
        rw [op_free hn269 hn270 hn271 hn272]
        have hn273 := ref166 p1068 p1069 p1055 p1053 p1056
        have hn274 := ref167 p1068 p1069 p1055 p1053 p1056
        have hn275 := ref168 p1068 p1069 p1055 p1053 p1056
        have hn276 := ref169 p1068 p1069 p1055 p1053 p1056
        rw [op_free hn273 hn274 hn275 hn276]
        rw [op_c1 (node p1068 (node p1068 (node (node (node (node p1068 p1068) p1069) (node (node p1068 p1068) p1069)) (node (node p1068 p1068) p1069)))) (node (node (node (node (node p1068 (node (node (node (node p1068 p1068) p1069) (node (node p1068 p1068) p1069)) (node (node p1068 p1068) p1069))) (node p1068 (node (node (node (node p1068 p1068) p1069) (node (node p1068 p1068) p1069)) (node (node p1068 p1068) p1069)))) p1055) (node (node p1053 p1053) p1056)) (node (node (node p1068 (node (node (node (node p1068 p1068) p1069) (node (node p1068 p1068) p1069)) (node (node p1068 p1068) p1069))) (node p1068 (node (node (node (node p1068 p1068) p1069) (node (node p1068 p1068) p1069)) (node (node p1068 p1068) p1069)))) p1055)) (node (node p1068 p1068) p1069)]
      rw [op_free hm209 hm226 hm243 hm260]
      have hn277 := ref170 p1054 p1055 p1053 p1056 v1
      have hn278 := ref171 p1054 p1055 p1053 p1056 v1
      have hn279 := ref172 p1054 p1055 p1053 p1056 v1
      have hn280 := ref173 p1054 p1055 p1053 p1056 v1
      rw [op_free hn277 hn278 hn279 hn280]
      have hn281 := ref174 v1 p1054 p1055 p1053 p1056
      have hn282 := ref175 v1 p1054 p1055 p1053 p1056
      have hn283 := ref176 v1 p1054 p1055 p1053 p1056
      have hn284 := ref177 v1 p1054 p1055 p1053 p1056
      rw [op_free hn281 hn282 hn283 hn284]
      have hn285 := ref178 v1 p1054 p1055 p1053 p1056
      have hn286 := ref179 v1 p1054 p1055 p1053 p1056
      have hn287 := ref180 v1 p1054 p1055 p1053 p1056
      have hn288 := ref181 v1 p1054 p1055 p1053 p1056
      rw [op_free hn285 hn286 hn287 hn288]
      rw [op_c1 v1 (node (node (node (node p1054 p1054) p1055) (node (node p1053 p1053) p1056)) (node (node p1054 p1054) p1055)) (node v1 p1054)]
    by_cases hm289 : c4 p1015 v0
    · obtain ⟨p1070, p1071, ea290, eb291⟩ := c4_elim hm289
      have e292 := (ea290).symm
      subst e292
      have e293 := (eb291).symm
      subst e293
      rw [op_c4 p1070 p1071 hm18 hm119 hm204]
      by_cases hm294 : c1 v1 (node (node p1070 p1070) p1071)
      · obtain ⟨p1072, p1073, p1074, ea295, eb296⟩ := c1_elim hm294
        have e297 := (ea295).symm
        subst e297
        have e298 := eb296
        subst e298
        rw [op_c1 (node (node p1070 p1070) p1071) p1073 p1074]
        have hn299 := ref182 p1070 p1071 p1073
        have hn300 := ref183 p1070 p1071 p1073
        have hn301 := ref184 p1070 p1071 p1073
        have hn302 := ref185 p1070 p1071 p1073
        rw [op_free hn299 hn300 hn301 hn302]
        have hn303 := ref186 p1070 p1071 p1073 p1074
        have hn304 := ref187 p1070 p1071 p1073 p1074
        have hn305 := ref188 p1070 p1071 p1073 p1074
        have hn306 := ref189 p1070 p1071 p1073 p1074
        rw [op_free hn303 hn304 hn305 hn306]
        have hn307 := ref190 p1070 p1071 p1073 p1074
        have hn308 := ref191 p1070 p1071 p1073 p1074
        have hn309 := ref192 p1070 p1071 p1073 p1074
        have hn310 := ref193 p1070 p1071 p1073 p1074
        rw [op_free hn307 hn308 hn309 hn310]
        rw [op_c1 (node (node (node (node p1070 p1070) p1071) (node (node p1073 p1073) p1074)) (node (node p1070 p1070) p1071)) (node p1070 (node (node (node (node p1070 p1070) p1071) (node (node p1070 p1070) p1071)) (node (node p1070 p1070) p1071))) p1073]
      by_cases hm311 : c2 v1 (node (node p1070 p1070) p1071)
      · obtain ⟨p1075, p1076, p1077, p1078, ea312, eb313⟩ := c2_elim hm311
        have e314 := (ea312).symm
        subst e314
        have e315 := Tr.node.inj eb313
        have e316 := e315.1
        subst e316
        have e317 := (e315.2).symm
        subst e317
        rw [op_c2 p1075 (node p1070 p1070) p1077 p1078 hm294]
        have hn318 := ref194 p1070 p1077 p1075 p1078
        have hn319 := ref195 p1070 p1077 p1075 p1078
        have hn320 := ref196 p1070 p1077 p1075 p1078
        have hn321 := ref197 p1070 p1077 p1075 p1078
        rw [op_free hn318 hn319 hn320 hn321]
        have hn322 := ref198 p1075 p1070 p1077 p1078
        have hn323 := ref199 p1075 p1070 p1077 p1078
        have hn324 := ref200 p1075 p1070 p1077 p1078
        have hn325 := ref201 p1075 p1070 p1077 p1078
        rw [op_free hn322 hn323 hn324 hn325]
        have hn326 := ref202 p1075 p1070 p1077 p1078
        have hn327 := ref203 p1075 p1070 p1077 p1078
        have hn328 := ref204 p1075 p1070 p1077 p1078
        have hn329 := ref205 p1075 p1070 p1077 p1078
        rw [op_free hn326 hn327 hn328 hn329]
        rw [op_c1 (node p1075 (node (node p1070 p1070) (node (node p1077 p1077) (node (node p1075 p1075) (node (node (node p1070 p1070) (node p1070 p1070)) p1078))))) (node p1070 (node (node (node (node p1070 p1070) (node (node p1077 p1077) (node (node p1075 p1075) (node (node (node p1070 p1070) (node p1070 p1070)) p1078)))) (node (node p1070 p1070) (node (node p1077 p1077) (node (node p1075 p1075) (node (node (node p1070 p1070) (node p1070 p1070)) p1078))))) (node (node p1070 p1070) (node (node p1077 p1077) (node (node p1075 p1075) (node (node (node p1070 p1070) (node p1070 p1070)) p1078)))))) p1077]
      by_cases hm330 : c3 v1 (node (node p1070 p1070) p1071)
      · obtain ⟨p1079, p1080, p1081, p1082, ea331, eb332⟩ := c3_elim hm330
        have e333 := (ea331).symm
        subst e333
        have e334 := Tr.node.inj eb332
        have e335 := Tr.node.inj e334.1
        have e336 := (e335.1).symm
        subst e336
        have e337 := Tr.node.inj e335.2
        have e338 := Tr.node.inj e337.1
        have e339 := (e338.1).symm
        subst e339
        have e340 := e337.2
        subst e340
        have e341 := (e334.2).symm
        subst e341
        rw [op_c3 p1079 p1079 p1081 p1081 hm294 hm311]
        have hn342 := ref206 p1079 p1081
        have hn343 := ref207 p1079 p1081
        have hn344 := ref208 p1079 p1081
        have hn345 := ref209 p1079 p1081
        rw [op_free hn342 hn343 hn344 hn345]
        have hn346 := ref210 p1079 p1081
        have hn347 := ref211 p1079 p1081
        have hn348 := ref212 p1079 p1081
        have hn349 := ref213 p1079 p1081
        rw [op_free hn346 hn347 hn348 hn349]
        have hn350 := ref214 p1079 p1081
        have hn351 := ref215 p1079 p1081
        have hn352 := ref216 p1079 p1081
        have hn353 := ref217 p1079 p1081
        rw [op_free hn350 hn351 hn352 hn353]
        rw [op_c1 (node p1079 (node (node (node (node p1079 p1079) p1081) (node (node p1079 p1079) p1081)) (node (node p1079 p1079) p1081))) (node (node (node p1079 p1079) p1081) (node (node (node (node (node (node p1079 p1079) p1081) (node (node p1079 p1079) p1081)) (node (node p1079 p1079) p1081)) (node (node (node (node p1079 p1079) p1081) (node (node p1079 p1079) p1081)) (node (node p1079 p1079) p1081))) (node (node (node (node p1079 p1079) p1081) (node (node p1079 p1079) p1081)) (node (node p1079 p1079) p1081)))) p1079]
      by_cases hm354 : c4 v1 (node (node p1070 p1070) p1071)
      · obtain ⟨p1083, p1084, ea355, eb356⟩ := c4_elim hm354
        have e357 := (ea355).symm
        subst e357
        have e358 := Tr.node.inj eb356
        have e359 := e358.1
        subst e359
        have e360 := (e358.2).symm
        subst e360
        rw [op_c4 (node p1070 p1070) p1084 hm294 hm311 hm330]
        have hn361 := ref218 p1070 p1084
        have hn362 := ref219 p1070 p1084
        have hn363 := ref220 p1070 p1084
        have hn364 := ref221 p1070 p1084
        rw [op_free hn361 hn362 hn363 hn364]
        have hn365 := ref222 p1070 p1084
        have hn366 := ref223 p1070 p1084
        have hn367 := ref224 p1070 p1084
        have hn368 := ref225 p1070 p1084
        rw [op_free hn365 hn366 hn367 hn368]
        have hn369 := ref226 p1070 p1084
        have hn370 := ref227 p1070 p1084
        have hn371 := ref228 p1070 p1084
        have hn372 := ref229 p1070 p1084
        rw [op_free hn369 hn370 hn371 hn372]
        rw [op_c1 (node (node p1070 p1070) (node (node p1070 p1070) (node (node (node (node (node p1070 p1070) (node p1070 p1070)) p1084) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)))) (node p1070 (node (node (node (node p1070 p1070) (node (node (node (node (node p1070 p1070) (node p1070 p1070)) p1084) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)) (node (node (node p1070 p1070) (node p1070 p1070)) p1084))) (node (node p1070 p1070) (node (node (node (node (node p1070 p1070) (node p1070 p1070)) p1084) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)))) (node (node p1070 p1070) (node (node (node (node (node p1070 p1070) (node p1070 p1070)) p1084) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)) (node (node (node p1070 p1070) (node p1070 p1070)) p1084))))) (node (node (node p1070 p1070) (node p1070 p1070)) p1084)]
      rw [op_free hm294 hm311 hm330 hm354]
      have hn373 := ref230 p1070 p1071 v1
      have hn374 := ref231 p1070 p1071 v1
      have hn375 := ref232 p1070 p1071 v1
      have hn376 := ref233 p1070 p1071 v1
      rw [op_free hn373 hn374 hn375 hn376]
      have hn377 := ref234 v1 p1070 p1071
      have hn378 := ref235 v1 p1070 p1071
      have hn379 := ref236 v1 p1070 p1071
      have hn380 := ref237 v1 p1070 p1071
      rw [op_free hn377 hn378 hn379 hn380]
      have hn381 := ref238 v1 p1070 p1071
      have hn382 := ref239 v1 p1070 p1071
      have hn383 := ref240 v1 p1070 p1071
      have hn384 := ref241 v1 p1070 p1071
      rw [op_free hn381 hn382 hn383 hn384]
      rw [op_c1 v1 (node p1070 (node (node (node (node p1070 p1070) p1071) (node (node p1070 p1070) p1071)) (node (node p1070 p1070) p1071))) (node v1 (node (node p1070 p1070) p1071))]
    rw [op_free hm18 hm119 hm204 hm289]
    by_cases hm385 : c1 v1 (node p1015 v0)
    · obtain ⟨p1085, p1086, p1087, ea386, eb387⟩ := c1_elim hm385
      have e388 := (ea386).symm
      subst e388
      have e389 := eb387
      subst e389
      rw [op_c1 (node p1015 v0) p1086 p1087]
      have hn390 := ref5 v0 p1086
      have hn391 := ref6 v0 p1086
      have hn392 := ref7 v0 p1086
      have hn393 := ref8 v0 p1086
      rw [op_free hn390 hn391 hn392 hn393]
      by_cases hm394 : c1 (node (node (node p1015 v0) (node (node p1086 p1086) p1087)) (node p1015 v0)) (node (node v0 v0) p1086)
      · obtain ⟨p1088, p1089, p1090, ea395, eb396⟩ := c1_elim hm394
        have e397 := Tr.node.inj ea395
        have e398 := Tr.node.inj e397.1
        have e399 := e398.1
        subst e399
        have e400 := Tr.node.inj e398.2
        have e401 := Tr.node.inj e400.1
        have e402 := e401.1
        subst e402
        have e403 := e400.2
        subst e403
        have e404 := Tr.node.inj eb396
        have e405 := e404.1
        subst e405
        have e406 := (e404.2).symm
        subst e406
        rw [op_c1 (node (node v0 v0) v0) v0 p1087]
        have hn407 := ref242 v0 p1087
        have hn408 := ref243 v0 p1087
        have hn409 := ref244 v0 p1087
        have hn410 := ref245 v0 p1087
        rw [op_free hn407 hn408 hn409 hn410]
        have hn411 := ref246 v0 p1087
        have hn412 := ref247 v0 p1087
        rw [op_c3 v0 v0 v0 p1087 hn411 hn412]
      have hn413 := ref248 p1015 v0 p1086 p1087
      have hn414 := ref249 p1015 v0 p1086 p1087
      have hn415 := ref250 p1015 v0 p1086 p1087
      rw [op_free hm394 hn413 hn414 hn415]
      have hn416 := ref251 p1015 v0 p1086 p1087
      have hn417 := ref252 p1015 v0 p1086 p1087
      have hn418 := ref253 p1015 v0 p1086 p1087
      have hn419 := ref254 p1015 v0 p1086 p1087
      rw [op_free hn416 hn417 hn418 hn419]
      rw [op_c1 (node (node (node p1015 v0) (node (node p1086 p1086) p1087)) (node p1015 v0)) v0 p1086]
    by_cases hm420 : c2 v1 (node p1015 v0)
    · obtain ⟨p1091, p1092, p1093, p1094, ea421, eb422⟩ := c2_elim hm420
      have e423 := (ea421).symm
      subst e423
      have e424 := Tr.node.inj eb422
      have e425 := e424.1
      subst e425
      have e426 := (e424.2).symm
      subst e426
      rw [op_c2 p1091 p1015 p1093 p1094 hm385]
      have hn427 := ref255 p1093 p1091 p1015 p1094
      have hn428 := ref256 p1093 p1091 p1015 p1094
      have hn429 := ref257 p1093 p1091 p1015 p1094
      have hn430 := ref258 p1093 p1091 p1015 p1094
      rw [op_free hn427 hn428 hn429 hn430]
      have hn431 := ref259 p1091 p1015 p1093 p1094
      have hn432 := ref260 p1091 p1015 p1093 p1094
      have hn433 := ref261 p1091 p1015 p1093 p1094
      have hn434 := ref262 p1091 p1015 p1093 p1094
      rw [op_free hn431 hn432 hn433 hn434]
      have hn435 := ref263 p1091 p1015 p1093 p1094
      have hn436 := ref264 p1091 p1015 p1093 p1094
      have hn437 := ref265 p1091 p1015 p1093 p1094
      have hn438 := ref266 p1091 p1015 p1093 p1094
      rw [op_free hn435 hn436 hn437 hn438]
      rw [op_c1 (node p1091 (node p1015 (node (node p1093 p1093) (node (node p1091 p1091) (node (node p1015 p1015) p1094))))) (node (node p1093 p1093) (node (node p1091 p1091) (node (node p1015 p1015) p1094))) p1093]
    by_cases hm439 : c3 v1 (node p1015 v0)
    · obtain ⟨p1095, p1096, p1097, p1098, ea440, eb441⟩ := c3_elim hm439
      have e442 := (ea440).symm
      subst e442
      have e443 := Tr.node.inj eb441
      have e444 := (e443.1).symm
      subst e444
      have e445 := (e443.2).symm
      subst e445
      rw [op_c3 p1095 p1096 p1097 p1098 hm385 hm420]
      have hn446 := ref267 p1096 p1097
      have hn447 := ref268 p1096 p1097
      have hn448 := ref269 p1096 p1097
      have hn449 := ref270 p1096 p1097
      rw [op_free hn446 hn447 hn448 hn449]
      have hn450 := ref271 p1095 p1096 p1097 p1098
      have hn451 := ref272 p1095 p1096 p1097 p1098
      have hn452 := ref273 p1095 p1096 p1097 p1098
      have hn453 := ref274 p1095 p1096 p1097 p1098
      rw [op_free hn450 hn451 hn452 hn453]
      have hn454 := ref275 p1095 p1096 p1097 p1098
      have hn455 := ref276 p1095 p1096 p1097 p1098
      have hn456 := ref277 p1095 p1096 p1097 p1098
      have hn457 := ref278 p1095 p1096 p1097 p1098
      rw [op_free hn454 hn455 hn456 hn457]
      rw [op_c1 (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) (node (node p1096 p1096) p1097) p1096]
    by_cases hm458 : c4 v1 (node p1015 v0)
    · obtain ⟨p1099, p1100, ea459, eb460⟩ := c4_elim hm458
      have e461 := (ea459).symm
      subst e461
      have e462 := Tr.node.inj eb460
      have e463 := e462.1
      subst e463
      have e464 := (e462.2).symm
      subst e464
      rw [op_c4 p1015 p1100 hm385 hm420 hm439]
      have hn465 := ref279 p1015 p1100
      have hn466 := ref280 p1015 p1100
      have hn467 := ref281 p1015 p1100
      have hn468 := ref282 p1015 p1100
      rw [op_free hn465 hn466 hn467 hn468]
      have hn469 := ref283 p1015 p1100
      have hn470 := ref284 p1015 p1100
      have hn471 := ref285 p1015 p1100
      have hn472 := ref286 p1015 p1100
      rw [op_free hn469 hn470 hn471 hn472]
      have hn473 := ref287 p1015 p1100
      have hn474 := ref288 p1015 p1100
      have hn475 := ref289 p1015 p1100
      have hn476 := ref290 p1015 p1100
      rw [op_free hn473 hn474 hn475 hn476]
      rw [op_c1 (node p1015 (node p1015 (node (node (node (node p1015 p1015) p1100) (node (node p1015 p1015) p1100)) (node (node p1015 p1015) p1100)))) (node (node (node (node p1015 p1015) p1100) (node (node p1015 p1015) p1100)) (node (node p1015 p1015) p1100)) (node (node p1015 p1015) p1100)]
    rw [op_free hm385 hm420 hm439 hm458]
    have hn477 := ref291 v0 v1 p1015
    have hn478 := ref292 v0 v1 p1015
    have hn479 := ref293 v0 v1 p1015
    have hn480 := ref294 v0 v1 p1015
    rw [op_free hn477 hn478 hn479 hn480]
    have hn481 := ref295 v1 v0 p1015
    have hn482 := ref296 v1 v0 p1015
    have hn483 := ref297 v1 v0 p1015
    have hn484 := ref298 v1 v0 p1015
    rw [op_free hn481 hn482 hn483 hn484]
    have hn485 := ref299 v1 v0 p1015
    have hn486 := ref300 v1 v0 p1015
    have hn487 := ref301 v1 v0 p1015
    have hn488 := ref302 v1 v0 p1015
    rw [op_free hn485 hn486 hn487 hn488]
    rw [op_c1 v1 v0 (node v1 (node p1015 v0))]
  by_cases hm489 : c2 v2 v0
  · obtain ⟨p1101, p1102, p1103, p1104, ea490, eb491⟩ := c2_elim hm489
    have e492 := (ea490).symm
    subst e492
    have e493 := (eb491).symm
    subst e493
    rw [op_c2 p1101 p1102 p1103 p1104 hm13]
    have hn494 := ref303 p1103 p1102 p1101 p1104
    have hn495 := ref304 p1103 p1102 p1101 p1104
    have hn496 := ref305 p1103 p1102 p1101 p1104
    have hn497 := ref306 p1103 p1102 p1101 p1104
    rw [op_free hn494 hn495 hn496 hn497]
    by_cases hm498 : c1 v1 (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))))
    · obtain ⟨p1105, p1106, p1107, ea499, eb500⟩ := c1_elim hm498
      have e501 := (ea499).symm
      subst e501
      have e502 := eb500
      subst e502
      rw [op_c1 (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104))))) p1106 p1107]
      have hn503 := ref62 p1102 p1103 p1101 p1104 p1106
      have hn504 := ref63 p1102 p1103 p1101 p1104 p1106
      have hn505 := ref64 p1102 p1103 p1101 p1104 p1106
      have hn506 := ref65 p1102 p1103 p1101 p1104 p1106
      rw [op_free hn503 hn504 hn505 hn506]
      have hn507 := ref307 p1103 p1102 p1101 p1104 p1106 p1107
      have hn508 := ref308 p1103 p1102 p1101 p1104 p1106 p1107
      have hn509 := ref309 p1103 p1102 p1101 p1104 p1106 p1107
      have hn510 := ref310 p1103 p1102 p1101 p1104 p1106 p1107
      rw [op_free hn507 hn508 hn509 hn510]
      have hn511 := ref311 p1103 p1102 p1101 p1104 p1106 p1107
      have hn512 := ref312 p1103 p1102 p1101 p1104 p1106 p1107
      have hn513 := ref313 p1103 p1102 p1101 p1104 p1106 p1107
      have hn514 := ref314 p1103 p1102 p1101 p1104 p1106 p1107
      rw [op_free hn511 hn512 hn513 hn514]
      rw [op_c1 (node (node (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104))))) (node (node p1106 p1106) p1107)) (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))))) (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) p1106]
    by_cases hm515 : c2 v1 (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))))
    · obtain ⟨p1108, p1109, p1110, p1111, ea516, eb517⟩ := c2_elim hm515
      have e518 := (ea516).symm
      subst e518
      have e519 := Tr.node.inj eb517
      have e520 := e519.1
      subst e520
      have e521 := Tr.node.inj e519.2
      have e522 := (e521.1).symm
      subst e522
      have e523 := Tr.node.inj e521.2
      have e524 := Tr.node.inj e523.1
      have e525 := e524.1
      subst e525
      have e526 := Tr.node.inj e523.2
      have e527 := Tr.node.inj e526.1
      have e528 := e527.1
      subst e528
      have e529 := e526.2
      subst e529
      rw [op_c2 p1101 p1101 p1110 (node (node (node p1110 p1110) (node p1110 p1110)) p1104) hm498]
      have hn530 := ref315 p1110 p1101 p1104
      have hn531 := ref316 p1110 p1101 p1104
      have hn532 := ref317 p1110 p1101 p1104
      have hn533 := ref318 p1110 p1101 p1104
      rw [op_free hn530 hn531 hn532 hn533]
      have hn534 := ref319 p1101 p1110 p1104
      have hn535 := ref320 p1101 p1110 p1104
      have hn536 := ref321 p1101 p1110 p1104
      have hn537 := ref322 p1101 p1110 p1104
      rw [op_free hn534 hn535 hn536 hn537]
      have hn538 := ref323 p1101 p1110 p1104
      have hn539 := ref324 p1101 p1110 p1104
      have hn540 := ref325 p1101 p1110 p1104
      have hn541 := ref326 p1101 p1110 p1104
      rw [op_free hn538 hn539 hn540 hn541]
      rw [op_c1 (node p1101 (node p1101 (node (node p1110 p1110) (node (node p1101 p1101) (node (node p1101 p1101) (node (node (node p1110 p1110) (node p1110 p1110)) p1104)))))) (node (node p1110 p1110) (node (node p1101 p1101) (node (node p1101 p1101) (node (node (node p1110 p1110) (node p1110 p1110)) p1104)))) p1110]
    have hn542 := ref327 v1 p1103 p1102 p1101 p1104
    have hn543 := ref328 v1 p1103 p1102 p1101 p1104
    rw [op_free hm498 hm515 hn542 hn543]
    have hn544 := ref329 p1102 p1103 p1101 p1104 v1
    have hn545 := ref330 p1102 p1103 p1101 p1104 v1
    have hn546 := ref331 p1102 p1103 p1101 p1104 v1
    have hn547 := ref332 p1102 p1103 p1101 p1104 v1
    rw [op_free hn544 hn545 hn546 hn547]
    have hn548 := ref333 v1 p1102 p1103 p1101 p1104
    have hn549 := ref334 v1 p1102 p1103 p1101 p1104
    have hn550 := ref335 v1 p1102 p1103 p1101 p1104
    have hn551 := ref336 v1 p1102 p1103 p1101 p1104
    rw [op_free hn548 hn549 hn550 hn551]
    have hn552 := ref337 v1 p1102 p1103 p1101 p1104
    have hn553 := ref338 v1 p1102 p1103 p1101 p1104
    have hn554 := ref339 v1 p1102 p1103 p1101 p1104
    have hn555 := ref340 v1 p1102 p1103 p1101 p1104
    rw [op_free hn552 hn553 hn554 hn555]
    rw [op_c1 v1 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node v1 (node p1103 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104))))))]
  by_cases hm556 : c3 v2 v0
  · obtain ⟨p1112, p1113, p1114, p1115, ea557, eb558⟩ := c3_elim hm556
    have e559 := (ea557).symm
    subst e559
    have e560 := (eb558).symm
    subst e560
    rw [op_c3 p1112 p1113 p1114 p1115 hm13 hm489]
    have hn561 := ref341 p1113 p1114 p1112 p1115
    have hn562 := ref342 p1113 p1114 p1112 p1115
    have hn563 := ref343 p1113 p1114 p1112 p1115
    have hn564 := ref344 p1113 p1114 p1112 p1115
    rw [op_free hn561 hn562 hn563 hn564]
    by_cases hm565 : c1 v1 (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))
    · obtain ⟨p1116, p1117, p1118, ea566, eb567⟩ := c1_elim hm565
      have e568 := (ea566).symm
      subst e568
      have e569 := eb567
      subst e569
      rw [op_c1 (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114))) p1117 p1118]
      have hn570 := ref122 p1113 p1114 p1112 p1115 p1117
      have hn571 := ref123 p1113 p1114 p1112 p1115 p1117
      have hn572 := ref124 p1113 p1114 p1112 p1115 p1117
      have hn573 := ref125 p1113 p1114 p1112 p1115 p1117
      rw [op_free hn570 hn571 hn572 hn573]
      have hn574 := ref345 p1113 p1114 p1112 p1115 p1117 p1118
      have hn575 := ref346 p1113 p1114 p1112 p1115 p1117 p1118
      have hn576 := ref347 p1113 p1114 p1112 p1115 p1117 p1118
      have hn577 := ref348 p1113 p1114 p1112 p1115 p1117 p1118
      rw [op_free hn574 hn575 hn576 hn577]
      have hn578 := ref349 p1113 p1114 p1112 p1115 p1117 p1118
      have hn579 := ref350 p1113 p1114 p1112 p1115 p1117 p1118
      have hn580 := ref351 p1113 p1114 p1112 p1115 p1117 p1118
      have hn581 := ref352 p1113 p1114 p1112 p1115 p1117 p1118
      rw [op_free hn578 hn579 hn580 hn581]
      rw [op_c1 (node (node (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114))) (node (node p1117 p1117) p1118)) (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))) (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)) p1117]
    by_cases hm582 : c2 v1 (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))
    · obtain ⟨p1119, p1120, p1121, p1122, ea583, eb584⟩ := c2_elim hm582
      have e585 := (ea583).symm
      subst e585
      have e586 := Tr.node.inj eb584
      have e587 := e586.1
      subst e587
      have e588 := Tr.node.inj e586.2
      have e589 := Tr.node.inj e588.1
      have e590 := e589.1
      subst e590
      have e591 := Tr.node.inj e589.2
      have e592 := Tr.node.inj e591.1
      have e593 := e592.1
      subst e593
      have e594 := (e591.2).symm
      subst e594
      have e595 := Tr.node.inj e588.2
      have e596 := Tr.node.inj e595.1
      have e597 := e596.1
      subst e597
      have e598 := (e595.2).symm
      subst e598
      rw [op_c2 p1112 p1112 (node (node p1112 p1112) (node (node p1112 p1112) p1122)) p1122 hm565]
      have hn599 := ref353 p1112 p1122
      have hn600 := ref354 p1112 p1122
      have hn601 := ref355 p1112 p1122
      have hn602 := ref356 p1112 p1122
      rw [op_free hn599 hn600 hn601 hn602]
      have hn603 := ref357 p1112 p1122
      have hn604 := ref358 p1112 p1122
      have hn605 := ref359 p1112 p1122
      have hn606 := ref360 p1112 p1122
      rw [op_free hn603 hn604 hn605 hn606]
      have hn607 := ref361 p1112 p1122
      have hn608 := ref362 p1112 p1122
      have hn609 := ref363 p1112 p1122
      have hn610 := ref364 p1112 p1122
      rw [op_free hn607 hn608 hn609 hn610]
      rw [op_c1 (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node (node p1112 p1112) p1122)) (node (node p1112 p1112) (node (node p1112 p1112) p1122))) (node (node p1112 p1112) (node (node p1112 p1112) p1122))))) (node (node (node (node p1112 p1112) (node (node p1112 p1112) p1122)) (node (node p1112 p1112) (node (node p1112 p1112) p1122))) (node (node p1112 p1112) (node (node p1112 p1112) p1122))) (node (node p1112 p1112) (node (node p1112 p1112) p1122))]
    have hn611 := ref365 v1 p1113 p1114 p1112 p1115
    by_cases hm612 : c4 v1 (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))
    · obtain ⟨p1123, p1124, ea613, eb614⟩ := c4_elim hm612
      have e615 := (ea613).symm
      subst e615
      have e616 := Tr.node.inj eb614
      have e617 := e616.1
      subst e617
      have e618 := Tr.node.inj e616.2
      have e619 := Tr.node.inj e618.1
      have e620 := Tr.node.inj e619.1
      have e621 := e620.2
      subst e621
      have e622 := Tr.node.inj e619.2
      have e623 := Tr.node.inj e622.1
      have e624 := e623.1
      subst e624
      have e625 := (e622.2).symm
      subst e625
      rw [op_c4 p1112 p1114 hm565 hm582 hn611]
      have hn626 := ref279 p1112 p1114
      have hn627 := ref280 p1112 p1114
      have hn628 := ref281 p1112 p1114
      have hn629 := ref282 p1112 p1114
      rw [op_free hn626 hn627 hn628 hn629]
      have hn630 := ref283 p1112 p1114
      have hn631 := ref284 p1112 p1114
      have hn632 := ref285 p1112 p1114
      have hn633 := ref286 p1112 p1114
      rw [op_free hn630 hn631 hn632 hn633]
      have hn634 := ref287 p1112 p1114
      have hn635 := ref288 p1112 p1114
      have hn636 := ref289 p1112 p1114
      have hn637 := ref290 p1112 p1114
      rw [op_free hn634 hn635 hn636 hn637]
      rw [op_c1 (node p1112 (node p1112 (node (node (node (node p1112 p1112) p1114) (node (node p1112 p1112) p1114)) (node (node p1112 p1112) p1114)))) (node (node (node (node p1112 p1112) p1114) (node (node p1112 p1112) p1114)) (node (node p1112 p1112) p1114)) (node (node p1112 p1112) p1114)]
    rw [op_free hm565 hm582 hn611 hm612]
    have hn638 := ref366 p1113 p1114 p1112 p1115 v1
    have hn639 := ref367 p1113 p1114 p1112 p1115 v1
    have hn640 := ref368 p1113 p1114 p1112 p1115 v1
    have hn641 := ref369 p1113 p1114 p1112 p1115 v1
    rw [op_free hn638 hn639 hn640 hn641]
    have hn642 := ref370 v1 p1113 p1114 p1112 p1115
    have hn643 := ref371 v1 p1113 p1114 p1112 p1115
    have hn644 := ref372 v1 p1113 p1114 p1112 p1115
    have hn645 := ref373 v1 p1113 p1114 p1112 p1115
    rw [op_free hn642 hn643 hn644 hn645]
    have hn646 := ref374 v1 p1113 p1114 p1112 p1115
    have hn647 := ref375 v1 p1113 p1114 p1112 p1115
    have hn648 := ref376 v1 p1113 p1114 p1112 p1115
    have hn649 := ref377 v1 p1113 p1114 p1112 p1115
    rw [op_free hn646 hn647 hn648 hn649]
    rw [op_c1 v1 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)) (node v1 (node p1113 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114))))]
  by_cases hm650 : c4 v2 v0
  · obtain ⟨p1125, p1126, ea651, eb652⟩ := c4_elim hm650
    have e653 := (ea651).symm
    subst e653
    have e654 := (eb652).symm
    subst e654
    rw [op_c4 p1125 p1126 hm13 hm489 hm556]
    have hn655 := ref378 p1125 p1126
    have hn656 := ref379 p1125 p1126
    have hn657 := ref380 p1125 p1126
    have hn658 := ref381 p1125 p1126
    rw [op_free hn655 hn656 hn657 hn658]
    by_cases hm659 : c1 v1 (node (node (node p1125 p1125) p1126) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126))))
    · obtain ⟨p1127, p1128, p1129, ea660, eb661⟩ := c1_elim hm659
      have e662 := (ea660).symm
      subst e662
      have e663 := eb661
      subst e663
      rw [op_c1 (node (node (node p1125 p1125) p1126) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126)))) p1128 p1129]
      have hn664 := ref182 p1125 p1126 p1128
      have hn665 := ref183 p1125 p1126 p1128
      have hn666 := ref184 p1125 p1126 p1128
      have hn667 := ref185 p1125 p1126 p1128
      rw [op_free hn664 hn665 hn666 hn667]
      have hn668 := ref382 p1125 p1126 p1128 p1129
      have hn669 := ref383 p1125 p1126 p1128 p1129
      have hn670 := ref384 p1125 p1126 p1128 p1129
      have hn671 := ref385 p1125 p1126 p1128 p1129
      rw [op_free hn668 hn669 hn670 hn671]
      have hn672 := ref386 p1125 p1126 p1128 p1129
      have hn673 := ref387 p1125 p1126 p1128 p1129
      have hn674 := ref388 p1125 p1126 p1128 p1129
      have hn675 := ref389 p1125 p1126 p1128 p1129
      rw [op_free hn672 hn673 hn674 hn675]
      rw [op_c1 (node (node (node (node (node p1125 p1125) p1126) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126)))) (node (node p1128 p1128) p1129)) (node (node (node p1125 p1125) p1126) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126))))) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126))) p1128]
    have hn676 := ref390 v1 p1125 p1126
    have hn677 := ref391 v1 p1125 p1126
    have hn678 := ref392 v1 p1125 p1126
    rw [op_free hm659 hn676 hn677 hn678]
    have hn679 := ref393 p1125 p1126 v1
    have hn680 := ref394 p1125 p1126 v1
    have hn681 := ref395 p1125 p1126 v1
    have hn682 := ref396 p1125 p1126 v1
    rw [op_free hn679 hn680 hn681 hn682]
    have hn683 := ref397 v1 p1125 p1126
    have hn684 := ref398 v1 p1125 p1126
    have hn685 := ref399 v1 p1125 p1126
    have hn686 := ref400 v1 p1125 p1126
    rw [op_free hn683 hn684 hn685 hn686]
    have hn687 := ref401 v1 p1125 p1126
    have hn688 := ref402 v1 p1125 p1126
    have hn689 := ref403 v1 p1125 p1126
    have hn690 := ref404 v1 p1125 p1126
    rw [op_free hn687 hn688 hn689 hn690]
    rw [op_c1 v1 (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126))) (node v1 (node (node (node p1125 p1125) p1126) (node p1125 (node (node (node (node p1125 p1125) p1126) (node (node p1125 p1125) p1126)) (node (node p1125 p1125) p1126)))))]
  rw [op_free hm13 hm489 hm556 hm650]
  by_cases hm691 : c1 (node v2 v0) v0
  · obtain ⟨p1130, p1131, p1132, ea692, eb693⟩ := c1_elim hm691
    have e694 := Tr.node.inj ea692
    have e695 := (e694.1).symm
    subst e695
    have e696 := e694.2
    subst e696
    rw [op_c1 v0 p1131 p1132]
    by_cases hm697 : c1 v1 p1131
    · obtain ⟨p1133, p1134, p1135, ea698, eb699⟩ := c1_elim hm697
      have e700 := (ea698).symm
      subst e700
      have e701 := eb699
      subst e701
      rw [op_c1 p1131 p1134 p1135]
      have hn702 := ref5 v0 p1134
      have hn703 := ref6 v0 p1134
      have hn704 := ref7 v0 p1134
      have hn705 := ref8 v0 p1134
      rw [op_free hn702 hn703 hn704 hn705]
      by_cases hm706 : c1 (node (node p1131 (node (node p1134 p1134) p1135)) p1131) (node (node v0 v0) p1134)
      · obtain ⟨p1136, p1137, p1138, ea707, eb708⟩ := c1_elim hm706
        have e709 := Tr.node.inj ea707
        have e710 := Tr.node.inj e709.1
        have e711 := e710.1
        subst e711
        have e712 := Tr.node.inj e710.2
        have e713 := Tr.node.inj e712.1
        have e714 := e713.1
        subst e714
        have e715 := e712.2
        subst e715
        have e716 := eb708
        subst e716
        rw [op_c1 (node (node v0 v0) p1134) p1134 p1135]
        have hn717 := ref9 p1134 v0 p1135
        have hn718 := ref10 p1134 v0 p1135
        have hn719 := ref11 p1134 v0 p1135
        have hn720 := ref12 p1134 v0 p1135
        rw [op_free hn717 hn718 hn719 hn720]
        have hn721 := ref13 p1134 v0 p1135
        have hn722 := ref14 p1134 v0 p1135
        rw [op_c3 p1134 v0 p1134 p1135 hn721 hn722]
      have hn723 := ref15 p1131 p1134 p1135 v0
      have hn724 := ref16 p1131 p1134 p1135 v0
      have hn725 := ref17 p1131 p1134 p1135 v0
      rw [op_free hm706 hn723 hn724 hn725]
      have hn726 := ref18 p1131 p1134 p1135 v0
      have hn727 := ref19 p1131 p1134 p1135 v0
      have hn728 := ref20 p1131 p1134 p1135 v0
      have hn729 := ref21 p1131 p1134 p1135 v0
      rw [op_free hn726 hn727 hn728 hn729]
      rw [op_c1 (node (node p1131 (node (node p1134 p1134) p1135)) p1131) v0 p1134]
    by_cases hm730 : c2 v1 p1131
    · obtain ⟨p1139, p1140, p1141, p1142, ea731, eb732⟩ := c2_elim hm730
      have e733 := (ea731).symm
      subst e733
      have e734 := (eb732).symm
      subst e734
      rw [op_c2 p1139 p1140 p1141 p1142 hm697]
      have hn735 := ref5 v0 p1141
      have hn736 := ref6 v0 p1141
      have hn737 := ref7 v0 p1141
      have hn738 := ref8 v0 p1141
      rw [op_free hn735 hn736 hn737 hn738]
      have hn739 := ref22 p1139 p1140 p1141 p1142 v0
      have hn740 := ref23 p1139 p1140 p1141 p1142 v0
      have hn741 := ref24 p1139 p1140 p1141 p1142 v0
      have hn742 := ref25 p1139 p1140 p1141 p1142 v0
      rw [op_free hn739 hn740 hn741 hn742]
      have hn743 := ref26 p1139 p1140 p1141 p1142 v0
      have hn744 := ref27 p1139 p1140 p1141 p1142 v0
      have hn745 := ref28 p1139 p1140 p1141 p1142 v0
      have hn746 := ref29 p1139 p1140 p1141 p1142 v0
      rw [op_free hn743 hn744 hn745 hn746]
      rw [op_c1 (node p1139 (node p1140 (node (node p1141 p1141) (node (node p1139 p1139) (node (node p1140 p1140) p1142))))) v0 p1141]
    by_cases hm747 : c3 v1 p1131
    · obtain ⟨p1143, p1144, p1145, p1146, ea748, eb749⟩ := c3_elim hm747
      have e750 := (ea748).symm
      subst e750
      have e751 := (eb749).symm
      subst e751
      rw [op_c3 p1143 p1144 p1145 p1146 hm697 hm730]
      have hn752 := ref5 v0 p1144
      have hn753 := ref6 v0 p1144
      have hn754 := ref7 v0 p1144
      have hn755 := ref8 v0 p1144
      rw [op_free hn752 hn753 hn754 hn755]
      have hn756 := ref30 p1143 p1144 p1145 p1146 v0
      have hn757 := ref31 p1143 p1144 p1145 p1146 v0
      have hn758 := ref32 p1143 p1144 p1145 p1146 v0
      have hn759 := ref33 p1143 p1144 p1145 p1146 v0
      rw [op_free hn756 hn757 hn758 hn759]
      have hn760 := ref34 p1143 p1144 p1145 p1146 v0
      have hn761 := ref35 p1143 p1144 p1145 p1146 v0
      have hn762 := ref36 p1143 p1144 p1145 p1146 v0
      have hn763 := ref37 p1143 p1144 p1145 p1146 v0
      rw [op_free hn760 hn761 hn762 hn763]
      rw [op_c1 (node p1143 (node (node (node (node p1144 p1144) p1145) (node (node p1143 p1143) p1146)) (node (node p1144 p1144) p1145))) v0 p1144]
    by_cases hm764 : c4 v1 p1131
    · obtain ⟨p1147, p1148, ea765, eb766⟩ := c4_elim hm764
      have e767 := (ea765).symm
      subst e767
      have e768 := (eb766).symm
      subst e768
      rw [op_c4 p1147 p1148 hm697 hm730 hm747]
      have hn769 := ref38 v0 p1147 p1148
      have hn770 := ref39 v0 p1147 p1148
      have hn771 := ref40 v0 p1147 p1148
      have hn772 := ref41 v0 p1147 p1148
      rw [op_free hn769 hn770 hn771 hn772]
      have hn773 := ref42 p1147 p1148 v0
      have hn774 := ref43 p1147 p1148 v0
      have hn775 := ref44 p1147 p1148 v0
      have hn776 := ref45 p1147 p1148 v0
      rw [op_free hn773 hn774 hn775 hn776]
      have hn777 := ref46 p1147 p1148 v0
      have hn778 := ref47 p1147 p1148 v0
      have hn779 := ref48 p1147 p1148 v0
      have hn780 := ref49 p1147 p1148 v0
      rw [op_free hn777 hn778 hn779 hn780]
      rw [op_c1 (node p1147 (node p1147 (node (node (node (node p1147 p1147) p1148) (node (node p1147 p1147) p1148)) (node (node p1147 p1147) p1148)))) v0 (node (node p1147 p1147) p1148)]
    rw [op_free hm697 hm730 hm747 hm764]
    have hn781 := ref50 v0 v1 p1131
    have hn782 := ref51 v0 v1 p1131
    have hn783 := ref52 v0 v1 p1131
    have hn784 := ref53 v0 v1 p1131
    rw [op_free hn781 hn782 hn783 hn784]
    have hn785 := ref54 v1 v0 p1131
    have hn786 := ref55 v1 v0 p1131
    have hn787 := ref56 v1 v0 p1131
    have hn788 := ref57 v1 v0 p1131
    rw [op_free hn785 hn786 hn787 hn788]
    have hn789 := ref58 v1 v0 p1131
    have hn790 := ref59 v1 v0 p1131
    have hn791 := ref60 v1 v0 p1131
    have hn792 := ref61 v1 v0 p1131
    rw [op_free hn789 hn790 hn791 hn792]
    rw [op_c1 v1 v0 (node v1 p1131)]
  by_cases hm793 : c2 (node v2 v0) v0
  · obtain ⟨p1149, p1150, p1151, p1152, ea794, eb795⟩ := c2_elim hm793
    have e796 := Tr.node.inj ea794
    have e797 := e796.1
    subst e797
    have e798 := (e796.2).symm
    subst e798
    rw [op_c2 v2 p1150 p1151 p1152 hm691]
    by_cases hm799 : c1 v1 p1151
    · obtain ⟨p1153, p1154, p1155, ea800, eb801⟩ := c1_elim hm799
      have e802 := (ea800).symm
      subst e802
      have e803 := eb801
      subst e803
      rw [op_c1 p1151 p1154 p1155]
      have hn804 := ref62 p1150 p1151 v2 p1152 p1154
      have hn805 := ref63 p1150 p1151 v2 p1152 p1154
      have hn806 := ref64 p1150 p1151 v2 p1152 p1154
      have hn807 := ref65 p1150 p1151 v2 p1152 p1154
      rw [op_free hn804 hn805 hn806 hn807]
      have hn808 := ref66 p1151 p1154 p1155 p1150 v2 p1152
      have hn809 := ref67 p1151 p1154 p1155 p1150 v2 p1152
      have hn810 := ref68 p1151 p1154 p1155 p1150 v2 p1152
      have hn811 := ref69 p1151 p1154 p1155 p1150 v2 p1152
      rw [op_free hn808 hn809 hn810 hn811]
      have hn812 := ref70 p1151 p1154 p1155 p1150 v2 p1152
      have hn813 := ref71 p1151 p1154 p1155 p1150 v2 p1152
      have hn814 := ref72 p1151 p1154 p1155 p1150 v2 p1152
      have hn815 := ref73 p1151 p1154 p1155 p1150 v2 p1152
      rw [op_free hn812 hn813 hn814 hn815]
      rw [op_c1 (node (node p1151 (node (node p1154 p1154) p1155)) p1151) (node p1150 (node (node p1151 p1151) (node (node v2 v2) (node (node p1150 p1150) p1152)))) p1154]
    by_cases hm816 : c2 v1 p1151
    · obtain ⟨p1156, p1157, p1158, p1159, ea817, eb818⟩ := c2_elim hm816
      have e819 := (ea817).symm
      subst e819
      have e820 := (eb818).symm
      subst e820
      rw [op_c2 p1156 p1157 p1158 p1159 hm799]
      have hn821 := ref74 p1150 p1157 p1158 p1156 p1159 v2 p1152
      have hn822 := ref75 p1150 p1157 p1158 p1156 p1159 v2 p1152
      have hn823 := ref76 p1150 p1157 p1158 p1156 p1159 v2 p1152
      have hn824 := ref77 p1150 p1157 p1158 p1156 p1159 v2 p1152
      rw [op_free hn821 hn822 hn823 hn824]
      have hn825 := ref78 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn826 := ref79 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn827 := ref80 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn828 := ref81 p1156 p1157 p1158 p1159 p1150 v2 p1152
      rw [op_free hn825 hn826 hn827 hn828]
      have hn829 := ref82 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn830 := ref83 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn831 := ref84 p1156 p1157 p1158 p1159 p1150 v2 p1152
      have hn832 := ref85 p1156 p1157 p1158 p1159 p1150 v2 p1152
      rw [op_free hn829 hn830 hn831 hn832]
      rw [op_c1 (node p1156 (node p1157 (node (node p1158 p1158) (node (node p1156 p1156) (node (node p1157 p1157) p1159))))) (node p1150 (node (node (node p1157 (node (node p1158 p1158) (node (node p1156 p1156) (node (node p1157 p1157) p1159)))) (node p1157 (node (node p1158 p1158) (node (node p1156 p1156) (node (node p1157 p1157) p1159))))) (node (node v2 v2) (node (node p1150 p1150) p1152)))) p1158]
    by_cases hm833 : c3 v1 p1151
    · obtain ⟨p1160, p1161, p1162, p1163, ea834, eb835⟩ := c3_elim hm833
      have e836 := (ea834).symm
      subst e836
      have e837 := (eb835).symm
      subst e837
      rw [op_c3 p1160 p1161 p1162 p1163 hm799 hm816]
      have hn838 := ref86 p1150 p1161 p1162 p1160 p1163 v2 p1152
      have hn839 := ref87 p1150 p1161 p1162 p1160 p1163 v2 p1152
      have hn840 := ref88 p1150 p1161 p1162 p1160 p1163 v2 p1152
      have hn841 := ref89 p1150 p1161 p1162 p1160 p1163 v2 p1152
      rw [op_free hn838 hn839 hn840 hn841]
      have hn842 := ref90 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn843 := ref91 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn844 := ref92 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn845 := ref93 p1160 p1161 p1162 p1163 p1150 v2 p1152
      rw [op_free hn842 hn843 hn844 hn845]
      have hn846 := ref94 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn847 := ref95 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn848 := ref96 p1160 p1161 p1162 p1163 p1150 v2 p1152
      have hn849 := ref97 p1160 p1161 p1162 p1163 p1150 v2 p1152
      rw [op_free hn846 hn847 hn848 hn849]
      rw [op_c1 (node p1160 (node (node (node (node p1161 p1161) p1162) (node (node p1160 p1160) p1163)) (node (node p1161 p1161) p1162))) (node p1150 (node (node (node (node (node (node p1161 p1161) p1162) (node (node p1160 p1160) p1163)) (node (node p1161 p1161) p1162)) (node (node (node (node p1161 p1161) p1162) (node (node p1160 p1160) p1163)) (node (node p1161 p1161) p1162))) (node (node v2 v2) (node (node p1150 p1150) p1152)))) p1161]
    by_cases hm850 : c4 v1 p1151
    · obtain ⟨p1164, p1165, ea851, eb852⟩ := c4_elim hm850
      have e853 := (ea851).symm
      subst e853
      have e854 := (eb852).symm
      subst e854
      rw [op_c4 p1164 p1165 hm799 hm816 hm833]
      have hn855 := ref98 p1150 p1164 p1165 v2 p1152
      have hn856 := ref99 p1150 p1164 p1165 v2 p1152
      have hn857 := ref100 p1150 p1164 p1165 v2 p1152
      have hn858 := ref101 p1150 p1164 p1165 v2 p1152
      rw [op_free hn855 hn856 hn857 hn858]
      have hn859 := ref102 p1164 p1165 p1150 v2 p1152
      have hn860 := ref103 p1164 p1165 p1150 v2 p1152
      have hn861 := ref104 p1164 p1165 p1150 v2 p1152
      have hn862 := ref105 p1164 p1165 p1150 v2 p1152
      rw [op_free hn859 hn860 hn861 hn862]
      have hn863 := ref106 p1164 p1165 p1150 v2 p1152
      have hn864 := ref107 p1164 p1165 p1150 v2 p1152
      have hn865 := ref108 p1164 p1165 p1150 v2 p1152
      have hn866 := ref109 p1164 p1165 p1150 v2 p1152
      rw [op_free hn863 hn864 hn865 hn866]
      rw [op_c1 (node p1164 (node p1164 (node (node (node (node p1164 p1164) p1165) (node (node p1164 p1164) p1165)) (node (node p1164 p1164) p1165)))) (node p1150 (node (node (node p1164 (node (node (node (node p1164 p1164) p1165) (node (node p1164 p1164) p1165)) (node (node p1164 p1164) p1165))) (node p1164 (node (node (node (node p1164 p1164) p1165) (node (node p1164 p1164) p1165)) (node (node p1164 p1164) p1165)))) (node (node v2 v2) (node (node p1150 p1150) p1152)))) (node (node p1164 p1164) p1165)]
    rw [op_free hm799 hm816 hm833 hm850]
    have hn867 := ref110 p1150 p1151 v2 p1152 v1
    have hn868 := ref111 p1150 p1151 v2 p1152 v1
    have hn869 := ref112 p1150 p1151 v2 p1152 v1
    have hn870 := ref113 p1150 p1151 v2 p1152 v1
    rw [op_free hn867 hn868 hn869 hn870]
    have hn871 := ref114 v1 p1150 p1151 v2 p1152
    have hn872 := ref115 v1 p1150 p1151 v2 p1152
    have hn873 := ref116 v1 p1150 p1151 v2 p1152
    have hn874 := ref117 v1 p1150 p1151 v2 p1152
    rw [op_free hn871 hn872 hn873 hn874]
    have hn875 := ref118 v1 p1150 p1151 v2 p1152
    have hn876 := ref119 v1 p1150 p1151 v2 p1152
    have hn877 := ref120 v1 p1150 p1151 v2 p1152
    have hn878 := ref121 v1 p1150 p1151 v2 p1152
    rw [op_free hn875 hn876 hn877 hn878]
    rw [op_c1 v1 (node p1150 (node (node p1151 p1151) (node (node v2 v2) (node (node p1150 p1150) p1152)))) (node v1 p1151)]
  by_cases hm879 : c3 (node v2 v0) v0
  · obtain ⟨p1166, p1167, p1168, p1169, ea880, eb881⟩ := c3_elim hm879
    have e882 := Tr.node.inj ea880
    have e883 := e882.1
    subst e883
    have e884 := (e882.2).symm
    subst e884
    rw [op_c3 v2 p1167 p1168 p1169 hm691 hm793]
    by_cases hm885 : c1 v1 p1167
    · obtain ⟨p1170, p1171, p1172, ea886, eb887⟩ := c1_elim hm885
      have e888 := (ea886).symm
      subst e888
      have e889 := eb887
      subst e889
      rw [op_c1 p1167 p1171 p1172]
      have hn890 := ref122 p1167 p1168 v2 p1169 p1171
      have hn891 := ref123 p1167 p1168 v2 p1169 p1171
      have hn892 := ref124 p1167 p1168 v2 p1169 p1171
      have hn893 := ref125 p1167 p1168 v2 p1169 p1171
      rw [op_free hn890 hn891 hn892 hn893]
      have hn894 := ref126 p1167 p1171 p1172 p1168 v2 p1169
      have hn895 := ref127 p1167 p1171 p1172 p1168 v2 p1169
      have hn896 := ref128 p1167 p1171 p1172 p1168 v2 p1169
      have hn897 := ref129 p1167 p1171 p1172 p1168 v2 p1169
      rw [op_free hn894 hn895 hn896 hn897]
      have hn898 := ref130 p1167 p1171 p1172 p1168 v2 p1169
      have hn899 := ref131 p1167 p1171 p1172 p1168 v2 p1169
      have hn900 := ref132 p1167 p1171 p1172 p1168 v2 p1169
      have hn901 := ref133 p1167 p1171 p1172 p1168 v2 p1169
      rw [op_free hn898 hn899 hn900 hn901]
      rw [op_c1 (node (node p1167 (node (node p1171 p1171) p1172)) p1167) (node (node (node (node p1167 p1167) p1168) (node (node v2 v2) p1169)) (node (node p1167 p1167) p1168)) p1171]
    by_cases hm902 : c2 v1 p1167
    · obtain ⟨p1173, p1174, p1175, p1176, ea903, eb904⟩ := c2_elim hm902
      have e905 := (ea903).symm
      subst e905
      have e906 := (eb904).symm
      subst e906
      rw [op_c2 p1173 p1174 p1175 p1176 hm885]
      have hn907 := ref134 p1174 p1175 p1173 p1176 p1168 v2 p1169
      have hn908 := ref135 p1174 p1175 p1173 p1176 p1168 v2 p1169
      have hn909 := ref136 p1174 p1175 p1173 p1176 p1168 v2 p1169
      have hn910 := ref137 p1174 p1175 p1173 p1176 p1168 v2 p1169
      rw [op_free hn907 hn908 hn909 hn910]
      have hn911 := ref138 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn912 := ref139 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn913 := ref140 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn914 := ref141 p1173 p1174 p1175 p1176 p1168 v2 p1169
      rw [op_free hn911 hn912 hn913 hn914]
      have hn915 := ref142 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn916 := ref143 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn917 := ref144 p1173 p1174 p1175 p1176 p1168 v2 p1169
      have hn918 := ref145 p1173 p1174 p1175 p1176 p1168 v2 p1169
      rw [op_free hn915 hn916 hn917 hn918]
      rw [op_c1 (node p1173 (node p1174 (node (node p1175 p1175) (node (node p1173 p1173) (node (node p1174 p1174) p1176))))) (node (node (node (node (node p1174 (node (node p1175 p1175) (node (node p1173 p1173) (node (node p1174 p1174) p1176)))) (node p1174 (node (node p1175 p1175) (node (node p1173 p1173) (node (node p1174 p1174) p1176))))) p1168) (node (node v2 v2) p1169)) (node (node (node p1174 (node (node p1175 p1175) (node (node p1173 p1173) (node (node p1174 p1174) p1176)))) (node p1174 (node (node p1175 p1175) (node (node p1173 p1173) (node (node p1174 p1174) p1176))))) p1168)) p1175]
    by_cases hm919 : c3 v1 p1167
    · obtain ⟨p1177, p1178, p1179, p1180, ea920, eb921⟩ := c3_elim hm919
      have e922 := (ea920).symm
      subst e922
      have e923 := (eb921).symm
      subst e923
      rw [op_c3 p1177 p1178 p1179 p1180 hm885 hm902]
      have hn924 := ref146 p1178 p1179 p1177 p1180 p1168 v2 p1169
      have hn925 := ref147 p1178 p1179 p1177 p1180 p1168 v2 p1169
      have hn926 := ref148 p1178 p1179 p1177 p1180 p1168 v2 p1169
      have hn927 := ref149 p1178 p1179 p1177 p1180 p1168 v2 p1169
      rw [op_free hn924 hn925 hn926 hn927]
      have hn928 := ref150 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn929 := ref151 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn930 := ref152 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn931 := ref153 p1177 p1178 p1179 p1180 p1168 v2 p1169
      rw [op_free hn928 hn929 hn930 hn931]
      have hn932 := ref154 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn933 := ref155 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn934 := ref156 p1177 p1178 p1179 p1180 p1168 v2 p1169
      have hn935 := ref157 p1177 p1178 p1179 p1180 p1168 v2 p1169
      rw [op_free hn932 hn933 hn934 hn935]
      rw [op_c1 (node p1177 (node (node (node (node p1178 p1178) p1179) (node (node p1177 p1177) p1180)) (node (node p1178 p1178) p1179))) (node (node (node (node (node (node (node (node p1178 p1178) p1179) (node (node p1177 p1177) p1180)) (node (node p1178 p1178) p1179)) (node (node (node (node p1178 p1178) p1179) (node (node p1177 p1177) p1180)) (node (node p1178 p1178) p1179))) p1168) (node (node v2 v2) p1169)) (node (node (node (node (node (node p1178 p1178) p1179) (node (node p1177 p1177) p1180)) (node (node p1178 p1178) p1179)) (node (node (node (node p1178 p1178) p1179) (node (node p1177 p1177) p1180)) (node (node p1178 p1178) p1179))) p1168)) p1178]
    by_cases hm936 : c4 v1 p1167
    · obtain ⟨p1181, p1182, ea937, eb938⟩ := c4_elim hm936
      have e939 := (ea937).symm
      subst e939
      have e940 := (eb938).symm
      subst e940
      rw [op_c4 p1181 p1182 hm885 hm902 hm919]
      have hn941 := ref158 p1181 p1182 p1168 v2 p1169
      have hn942 := ref159 p1181 p1182 p1168 v2 p1169
      have hn943 := ref160 p1181 p1182 p1168 v2 p1169
      have hn944 := ref161 p1181 p1182 p1168 v2 p1169
      rw [op_free hn941 hn942 hn943 hn944]
      have hn945 := ref162 p1181 p1182 p1168 v2 p1169
      have hn946 := ref163 p1181 p1182 p1168 v2 p1169
      have hn947 := ref164 p1181 p1182 p1168 v2 p1169
      have hn948 := ref165 p1181 p1182 p1168 v2 p1169
      rw [op_free hn945 hn946 hn947 hn948]
      have hn949 := ref166 p1181 p1182 p1168 v2 p1169
      have hn950 := ref167 p1181 p1182 p1168 v2 p1169
      have hn951 := ref168 p1181 p1182 p1168 v2 p1169
      have hn952 := ref169 p1181 p1182 p1168 v2 p1169
      rw [op_free hn949 hn950 hn951 hn952]
      rw [op_c1 (node p1181 (node p1181 (node (node (node (node p1181 p1181) p1182) (node (node p1181 p1181) p1182)) (node (node p1181 p1181) p1182)))) (node (node (node (node (node p1181 (node (node (node (node p1181 p1181) p1182) (node (node p1181 p1181) p1182)) (node (node p1181 p1181) p1182))) (node p1181 (node (node (node (node p1181 p1181) p1182) (node (node p1181 p1181) p1182)) (node (node p1181 p1181) p1182)))) p1168) (node (node v2 v2) p1169)) (node (node (node p1181 (node (node (node (node p1181 p1181) p1182) (node (node p1181 p1181) p1182)) (node (node p1181 p1181) p1182))) (node p1181 (node (node (node (node p1181 p1181) p1182) (node (node p1181 p1181) p1182)) (node (node p1181 p1181) p1182)))) p1168)) (node (node p1181 p1181) p1182)]
    rw [op_free hm885 hm902 hm919 hm936]
    have hn953 := ref170 p1167 p1168 v2 p1169 v1
    have hn954 := ref171 p1167 p1168 v2 p1169 v1
    have hn955 := ref172 p1167 p1168 v2 p1169 v1
    have hn956 := ref173 p1167 p1168 v2 p1169 v1
    rw [op_free hn953 hn954 hn955 hn956]
    have hn957 := ref174 v1 p1167 p1168 v2 p1169
    have hn958 := ref175 v1 p1167 p1168 v2 p1169
    have hn959 := ref176 v1 p1167 p1168 v2 p1169
    have hn960 := ref177 v1 p1167 p1168 v2 p1169
    rw [op_free hn957 hn958 hn959 hn960]
    have hn961 := ref178 v1 p1167 p1168 v2 p1169
    have hn962 := ref179 v1 p1167 p1168 v2 p1169
    have hn963 := ref180 v1 p1167 p1168 v2 p1169
    have hn964 := ref181 v1 p1167 p1168 v2 p1169
    rw [op_free hn961 hn962 hn963 hn964]
    rw [op_c1 v1 (node (node (node (node p1167 p1167) p1168) (node (node v2 v2) p1169)) (node (node p1167 p1167) p1168)) (node v1 p1167)]
  by_cases hm965 : c4 (node v2 v0) v0
  · obtain ⟨p1183, p1184, ea966, eb967⟩ := c4_elim hm965
    have e968 := Tr.node.inj ea966
    have e969 := e968.1
    subst e969
    have e970 := (e968.2).symm
    subst e970
    rw [op_c4 v2 p1184 hm691 hm793 hm879]
    by_cases hm971 : c1 v1 (node (node v2 v2) p1184)
    · obtain ⟨p1185, p1186, p1187, ea972, eb973⟩ := c1_elim hm971
      have e974 := (ea972).symm
      subst e974
      have e975 := eb973
      subst e975
      rw [op_c1 (node (node v2 v2) p1184) p1186 p1187]
      have hn976 := ref182 v2 p1184 p1186
      have hn977 := ref183 v2 p1184 p1186
      have hn978 := ref184 v2 p1184 p1186
      have hn979 := ref185 v2 p1184 p1186
      rw [op_free hn976 hn977 hn978 hn979]
      have hn980 := ref186 v2 p1184 p1186 p1187
      have hn981 := ref187 v2 p1184 p1186 p1187
      have hn982 := ref188 v2 p1184 p1186 p1187
      have hn983 := ref189 v2 p1184 p1186 p1187
      rw [op_free hn980 hn981 hn982 hn983]
      have hn984 := ref190 v2 p1184 p1186 p1187
      have hn985 := ref191 v2 p1184 p1186 p1187
      have hn986 := ref192 v2 p1184 p1186 p1187
      have hn987 := ref193 v2 p1184 p1186 p1187
      rw [op_free hn984 hn985 hn986 hn987]
      rw [op_c1 (node (node (node (node v2 v2) p1184) (node (node p1186 p1186) p1187)) (node (node v2 v2) p1184)) (node v2 (node (node (node (node v2 v2) p1184) (node (node v2 v2) p1184)) (node (node v2 v2) p1184))) p1186]
    by_cases hm988 : c2 v1 (node (node v2 v2) p1184)
    · obtain ⟨p1188, p1189, p1190, p1191, ea989, eb990⟩ := c2_elim hm988
      have e991 := (ea989).symm
      subst e991
      have e992 := Tr.node.inj eb990
      have e993 := e992.1
      subst e993
      have e994 := (e992.2).symm
      subst e994
      rw [op_c2 p1188 (node v2 v2) p1190 p1191 hm971]
      have hn995 := ref194 v2 p1190 p1188 p1191
      have hn996 := ref195 v2 p1190 p1188 p1191
      have hn997 := ref196 v2 p1190 p1188 p1191
      have hn998 := ref197 v2 p1190 p1188 p1191
      rw [op_free hn995 hn996 hn997 hn998]
      have hn999 := ref198 p1188 v2 p1190 p1191
      have hn1000 := ref199 p1188 v2 p1190 p1191
      have hn1001 := ref200 p1188 v2 p1190 p1191
      have hn1002 := ref201 p1188 v2 p1190 p1191
      rw [op_free hn999 hn1000 hn1001 hn1002]
      have hn1003 := ref202 p1188 v2 p1190 p1191
      have hn1004 := ref203 p1188 v2 p1190 p1191
      have hn1005 := ref204 p1188 v2 p1190 p1191
      have hn1006 := ref205 p1188 v2 p1190 p1191
      rw [op_free hn1003 hn1004 hn1005 hn1006]
      rw [op_c1 (node p1188 (node (node v2 v2) (node (node p1190 p1190) (node (node p1188 p1188) (node (node (node v2 v2) (node v2 v2)) p1191))))) (node v2 (node (node (node (node v2 v2) (node (node p1190 p1190) (node (node p1188 p1188) (node (node (node v2 v2) (node v2 v2)) p1191)))) (node (node v2 v2) (node (node p1190 p1190) (node (node p1188 p1188) (node (node (node v2 v2) (node v2 v2)) p1191))))) (node (node v2 v2) (node (node p1190 p1190) (node (node p1188 p1188) (node (node (node v2 v2) (node v2 v2)) p1191)))))) p1190]
    by_cases hm1007 : c3 v1 (node (node v2 v2) p1184)
    · obtain ⟨p1192, p1193, p1194, p1195, ea1008, eb1009⟩ := c3_elim hm1007
      have e1010 := (ea1008).symm
      subst e1010
      have e1011 := Tr.node.inj eb1009
      have e1012 := Tr.node.inj e1011.1
      have e1013 := (e1012.1).symm
      subst e1013
      have e1014 := Tr.node.inj e1012.2
      have e1015 := Tr.node.inj e1014.1
      have e1016 := (e1015.1).symm
      subst e1016
      have e1017 := e1014.2
      subst e1017
      have e1018 := (e1011.2).symm
      subst e1018
      rw [op_c3 p1192 p1192 p1194 p1194 hm971 hm988]
      have hn1019 := ref206 p1192 p1194
      have hn1020 := ref207 p1192 p1194
      have hn1021 := ref208 p1192 p1194
      have hn1022 := ref209 p1192 p1194
      rw [op_free hn1019 hn1020 hn1021 hn1022]
      have hn1023 := ref210 p1192 p1194
      have hn1024 := ref211 p1192 p1194
      have hn1025 := ref212 p1192 p1194
      have hn1026 := ref213 p1192 p1194
      rw [op_free hn1023 hn1024 hn1025 hn1026]
      have hn1027 := ref214 p1192 p1194
      have hn1028 := ref215 p1192 p1194
      have hn1029 := ref216 p1192 p1194
      have hn1030 := ref217 p1192 p1194
      rw [op_free hn1027 hn1028 hn1029 hn1030]
      rw [op_c1 (node p1192 (node (node (node (node p1192 p1192) p1194) (node (node p1192 p1192) p1194)) (node (node p1192 p1192) p1194))) (node (node (node p1192 p1192) p1194) (node (node (node (node (node (node p1192 p1192) p1194) (node (node p1192 p1192) p1194)) (node (node p1192 p1192) p1194)) (node (node (node (node p1192 p1192) p1194) (node (node p1192 p1192) p1194)) (node (node p1192 p1192) p1194))) (node (node (node (node p1192 p1192) p1194) (node (node p1192 p1192) p1194)) (node (node p1192 p1192) p1194)))) p1192]
    by_cases hm1031 : c4 v1 (node (node v2 v2) p1184)
    · obtain ⟨p1196, p1197, ea1032, eb1033⟩ := c4_elim hm1031
      have e1034 := (ea1032).symm
      subst e1034
      have e1035 := Tr.node.inj eb1033
      have e1036 := e1035.1
      subst e1036
      have e1037 := (e1035.2).symm
      subst e1037
      rw [op_c4 (node v2 v2) p1197 hm971 hm988 hm1007]
      have hn1038 := ref218 v2 p1197
      have hn1039 := ref219 v2 p1197
      have hn1040 := ref220 v2 p1197
      have hn1041 := ref221 v2 p1197
      rw [op_free hn1038 hn1039 hn1040 hn1041]
      have hn1042 := ref222 v2 p1197
      have hn1043 := ref223 v2 p1197
      have hn1044 := ref224 v2 p1197
      have hn1045 := ref225 v2 p1197
      rw [op_free hn1042 hn1043 hn1044 hn1045]
      have hn1046 := ref226 v2 p1197
      have hn1047 := ref227 v2 p1197
      have hn1048 := ref228 v2 p1197
      have hn1049 := ref229 v2 p1197
      rw [op_free hn1046 hn1047 hn1048 hn1049]
      rw [op_c1 (node (node v2 v2) (node (node v2 v2) (node (node (node (node (node v2 v2) (node v2 v2)) p1197) (node (node (node v2 v2) (node v2 v2)) p1197)) (node (node (node v2 v2) (node v2 v2)) p1197)))) (node v2 (node (node (node (node v2 v2) (node (node (node (node (node v2 v2) (node v2 v2)) p1197) (node (node (node v2 v2) (node v2 v2)) p1197)) (node (node (node v2 v2) (node v2 v2)) p1197))) (node (node v2 v2) (node (node (node (node (node v2 v2) (node v2 v2)) p1197) (node (node (node v2 v2) (node v2 v2)) p1197)) (node (node (node v2 v2) (node v2 v2)) p1197)))) (node (node v2 v2) (node (node (node (node (node v2 v2) (node v2 v2)) p1197) (node (node (node v2 v2) (node v2 v2)) p1197)) (node (node (node v2 v2) (node v2 v2)) p1197))))) (node (node (node v2 v2) (node v2 v2)) p1197)]
    rw [op_free hm971 hm988 hm1007 hm1031]
    have hn1050 := ref230 v2 p1184 v1
    have hn1051 := ref231 v2 p1184 v1
    have hn1052 := ref232 v2 p1184 v1
    have hn1053 := ref233 v2 p1184 v1
    rw [op_free hn1050 hn1051 hn1052 hn1053]
    have hn1054 := ref234 v1 v2 p1184
    have hn1055 := ref235 v1 v2 p1184
    have hn1056 := ref236 v1 v2 p1184
    have hn1057 := ref237 v1 v2 p1184
    rw [op_free hn1054 hn1055 hn1056 hn1057]
    have hn1058 := ref238 v1 v2 p1184
    have hn1059 := ref239 v1 v2 p1184
    have hn1060 := ref240 v1 v2 p1184
    have hn1061 := ref241 v1 v2 p1184
    rw [op_free hn1058 hn1059 hn1060 hn1061]
    rw [op_c1 v1 (node v2 (node (node (node (node v2 v2) p1184) (node (node v2 v2) p1184)) (node (node v2 v2) p1184))) (node v1 (node (node v2 v2) p1184))]
  rw [op_free hm691 hm793 hm879 hm965]
  by_cases hm1062 : c1 v1 (node (node v2 v0) v0)
  · obtain ⟨p1198, p1199, p1200, ea1063, eb1064⟩ := c1_elim hm1062
    have e1065 := (ea1063).symm
    subst e1065
    have e1066 := eb1064
    subst e1066
    rw [op_c1 (node (node v2 v0) v0) p1199 p1200]
    have hn1067 := ref5 v0 p1199
    have hn1068 := ref6 v0 p1199
    have hn1069 := ref7 v0 p1199
    have hn1070 := ref8 v0 p1199
    rw [op_free hn1067 hn1068 hn1069 hn1070]
    by_cases hm1071 : c1 (node (node (node (node v2 v0) v0) (node (node p1199 p1199) p1200)) (node (node v2 v0) v0)) (node (node v0 v0) p1199)
    · obtain ⟨p1201, p1202, p1203, ea1072, eb1073⟩ := c1_elim hm1071
      have e1074 := Tr.node.inj ea1072
      have e1075 := Tr.node.inj e1074.1
      have e1076 := e1075.1
      subst e1076
      have e1077 := Tr.node.inj e1075.2
      have e1078 := Tr.node.inj e1077.1
      have e1079 := e1078.1
      subst e1079
      have e1080 := e1077.2
      subst e1080
      have e1081 := Tr.node.inj eb1073
      have e1082 := Tr.node.inj e1081.1
      have e1083 := e1082.1
      subst e1083
      have e1084 := (e1081.2).symm
      subst e1084
      rw [op_c1 (node (node v0 v0) v0) v0 p1200]
      have hn1085 := ref242 v0 p1200
      have hn1086 := ref243 v0 p1200
      have hn1087 := ref244 v0 p1200
      have hn1088 := ref245 v0 p1200
      rw [op_free hn1085 hn1086 hn1087 hn1088]
      have hn1089 := ref246 v0 p1200
      have hn1090 := ref247 v0 p1200
      rw [op_c3 v0 v0 v0 p1200 hn1089 hn1090]
    have hn1091 := ref405 v2 v0 p1199 p1200
    have hn1092 := ref406 v2 v0 p1199 p1200
    have hn1093 := ref407 v2 v0 p1199 p1200
    rw [op_free hm1071 hn1091 hn1092 hn1093]
    have hn1094 := ref408 v2 v0 p1199 p1200
    have hn1095 := ref409 v2 v0 p1199 p1200
    have hn1096 := ref410 v2 v0 p1199 p1200
    have hn1097 := ref411 v2 v0 p1199 p1200
    rw [op_free hn1094 hn1095 hn1096 hn1097]
    rw [op_c1 (node (node (node (node v2 v0) v0) (node (node p1199 p1199) p1200)) (node (node v2 v0) v0)) v0 p1199]
  have hn1098 := ref412 v1 v2 v0
  by_cases hm1099 : c3 v1 (node (node v2 v0) v0)
  · obtain ⟨p1204, p1205, p1206, p1207, ea1100, eb1101⟩ := c3_elim hm1099
    have e1102 := (ea1100).symm
    subst e1102
    have e1103 := Tr.node.inj eb1101
    have e1104 := Tr.node.inj e1103.1
    have e1105 := (e1104.1).symm
    subst e1105
    have e1106 := (e1104.2).symm
    subst e1106
    have e1107 := Tr.node.inj e1103.2
    have e1108 := Tr.node.inj e1107.1
    have e1109 := e1108.1
    subst e1109
    have e1110 := (e1107.2).symm
    subst e1110
    rw [op_c3 p1204 p1204 p1206 p1206 hm1062 hn1098]
    have hn1111 := ref267 p1204 p1206
    have hn1112 := ref268 p1204 p1206
    have hn1113 := ref269 p1204 p1206
    have hn1114 := ref270 p1204 p1206
    rw [op_free hn1111 hn1112 hn1113 hn1114]
    have hn1115 := ref413 p1204 p1206
    have hn1116 := ref414 p1204 p1206
    have hn1117 := ref415 p1204 p1206
    have hn1118 := ref416 p1204 p1206
    rw [op_free hn1115 hn1116 hn1117 hn1118]
    have hn1119 := ref417 p1204 p1206
    have hn1120 := ref418 p1204 p1206
    have hn1121 := ref419 p1204 p1206
    have hn1122 := ref420 p1204 p1206
    rw [op_free hn1119 hn1120 hn1121 hn1122]
    rw [op_c1 (node p1204 (node (node (node (node p1204 p1204) p1206) (node (node p1204 p1204) p1206)) (node (node p1204 p1204) p1206))) (node (node p1204 p1204) p1206) p1204]
  have hn1123 := ref421 v1 v2 v0
  rw [op_free hm1062 hn1098 hm1099 hn1123]
  have hn1124 := ref422 v0 v1 v2
  have hn1125 := ref423 v0 v1 v2
  have hn1126 := ref424 v0 v1 v2
  have hn1127 := ref425 v0 v1 v2
  rw [op_free hn1124 hn1125 hn1126 hn1127]
  have hn1128 := ref426 v1 v0 v2
  have hn1129 := ref427 v1 v0 v2
  have hn1130 := ref428 v1 v0 v2
  have hn1131 := ref429 v1 v0 v2
  rw [op_free hn1128 hn1129 hn1130 hn1131]
  have hn1132 := ref430 v1 v0 v2
  have hn1133 := ref431 v1 v0 v2
  have hn1134 := ref432 v1 v0 v2
  have hn1135 := ref433 v1 v0 v2
  rw [op_free hn1132 hn1133 hn1134 hn1135]
  rw [op_c1 v1 v0 (node v1 (node (node v2 v0) v0))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v1 (mop (mop v2 v0) v0)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*((((x*(x*z))*y)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f v1 (f (f (f (f v0 (f v0 v2)) v1) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A6fbbed620b

#print axioms MDLab.TM10.A6fbbed620b.model
