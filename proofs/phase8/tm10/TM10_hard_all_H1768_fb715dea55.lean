/-!
# A term model for  x = y*(y*((((z*w)*y)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Afb715dea55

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

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2) := by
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

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  have e10 := (e9.1).symm
  subst e10
  have e11 := e9.2
  subst e11
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref66 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) v2)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2) := by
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
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2) := by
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

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2) := by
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
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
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
  have e8 := e1.2
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref75 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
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

theorem ref76 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v4 v4) v2)) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v3))))) := by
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

theorem ref77 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref78 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0) := by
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

theorem ref79 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0) := by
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
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref80 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref81 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref82 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref84 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) v0)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref85 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref86 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref87 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref88 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1)) := by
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

theorem ref90 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1)) := by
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
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref91 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1)) := by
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

theorem ref92 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1)) := by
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
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref93 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref94 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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

theorem ref95 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 v2) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 v2) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 v2) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 v2) v3)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3))) := by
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

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3))) := by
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

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3))) := by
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

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref106 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3)))) v0 := by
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
  have e10 := (e7.2).symm
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref107 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3)))) v0 := by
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

theorem ref108 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node v2 v2) v3)))) v0 := by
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

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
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
  have e10 := e8.2
  subst e10
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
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

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) (node (node v4 v4) v2)) (node (node (node v0 v1) (node (node v2 v2) v3)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref117 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref118 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref119 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 v3)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref120 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref121 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node v2 v3))) := by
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

theorem ref122 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node v2 v3))) := by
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

theorem ref123 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node v2 v3))) := by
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

theorem ref124 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node v2 v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref125 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node v2 v3)))) v0 := by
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
  have e9 := (e7.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref126 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node v2 v3)))) v0 := by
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

theorem ref127 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node v2 v3)))) v0 := by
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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op v3 v2)))) v1) v1) := by
  have hn9 := ref1 v0
  have hn10 := ref2 v0
  have hn11 := ref3 v0
  have hn12 := ref4 v0
  rw [op_free hn9 hn10 hn11 hn12]
  by_cases hm13 : c1 v3 v2
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v2 p1015 p1016]
    by_cases hm18 : c1 v1 p1015
    · obtain ⟨p1017, p1018, p1019, ea19, eb20⟩ := c1_elim hm18
      have e21 := (ea19).symm
      subst e21
      have e22 := eb20
      subst e22
      rw [op_c1 p1015 p1018 p1019]
      have hn23 := ref5 v0 p1018
      have hn24 := ref6 v0 p1018
      have hn25 := ref7 v0 p1018
      have hn26 := ref8 v0 p1018
      rw [op_free hn23 hn24 hn25 hn26]
      by_cases hm27 : c1 (node (node p1015 (node (node p1018 p1018) p1019)) p1015) (node (node v0 v0) p1018)
      · obtain ⟨p1020, p1021, p1022, ea28, eb29⟩ := c1_elim hm27
        have e30 := Tr.node.inj ea28
        have e31 := Tr.node.inj e30.1
        have e32 := e31.1
        subst e32
        have e33 := Tr.node.inj e31.2
        have e34 := Tr.node.inj e33.1
        have e35 := e34.1
        subst e35
        have e36 := e33.2
        subst e36
        have e37 := eb29
        subst e37
        rw [op_c1 (node (node v0 v0) p1018) p1018 p1019]
        have hn38 := ref9 p1018 v0 p1019
        have hn39 := ref10 p1018 v0 p1019
        have hn40 := ref11 p1018 v0 p1019
        have hn41 := ref12 p1018 v0 p1019
        rw [op_free hn38 hn39 hn40 hn41]
        have hn42 := ref13 p1018 v0 p1019
        have hn43 := ref14 p1018 v0 p1019
        rw [op_c3 p1018 v0 p1018 p1019 hn42 hn43]
      have hn44 := ref15 p1015 p1018 p1019 v0
      have hn45 := ref16 p1015 p1018 p1019 v0
      have hn46 := ref17 p1015 p1018 p1019 v0
      rw [op_free hm27 hn44 hn45 hn46]
      have hn47 := ref18 p1015 p1018 p1019 v0
      have hn48 := ref19 p1015 p1018 p1019 v0
      have hn49 := ref20 p1015 p1018 p1019 v0
      have hn50 := ref21 p1015 p1018 p1019 v0
      rw [op_free hn47 hn48 hn49 hn50]
      rw [op_c1 (node (node p1015 (node (node p1018 p1018) p1019)) p1015) v0 p1018]
    by_cases hm51 : c2 v1 p1015
    · obtain ⟨p1023, p1024, p1025, p1026, ea52, eb53⟩ := c2_elim hm51
      have e54 := (ea52).symm
      subst e54
      have e55 := (eb53).symm
      subst e55
      rw [op_c2 p1023 p1024 p1025 p1026 hm18]
      have hn56 := ref5 v0 p1025
      have hn57 := ref6 v0 p1025
      have hn58 := ref7 v0 p1025
      have hn59 := ref8 v0 p1025
      rw [op_free hn56 hn57 hn58 hn59]
      have hn60 := ref22 p1023 p1024 p1025 p1026 v0
      have hn61 := ref23 p1023 p1024 p1025 p1026 v0
      have hn62 := ref24 p1023 p1024 p1025 p1026 v0
      have hn63 := ref25 p1023 p1024 p1025 p1026 v0
      rw [op_free hn60 hn61 hn62 hn63]
      have hn64 := ref26 p1023 p1024 p1025 p1026 v0
      have hn65 := ref27 p1023 p1024 p1025 p1026 v0
      have hn66 := ref28 p1023 p1024 p1025 p1026 v0
      have hn67 := ref29 p1023 p1024 p1025 p1026 v0
      rw [op_free hn64 hn65 hn66 hn67]
      rw [op_c1 (node p1023 (node p1024 (node (node p1025 p1025) (node (node p1023 p1023) (node (node p1024 p1024) p1026))))) v0 p1025]
    by_cases hm68 : c3 v1 p1015
    · obtain ⟨p1027, p1028, p1029, p1030, ea69, eb70⟩ := c3_elim hm68
      have e71 := (ea69).symm
      subst e71
      have e72 := (eb70).symm
      subst e72
      rw [op_c3 p1027 p1028 p1029 p1030 hm18 hm51]
      have hn73 := ref5 v0 p1028
      have hn74 := ref6 v0 p1028
      have hn75 := ref7 v0 p1028
      have hn76 := ref8 v0 p1028
      rw [op_free hn73 hn74 hn75 hn76]
      have hn77 := ref30 p1027 p1028 p1029 p1030 v0
      have hn78 := ref31 p1027 p1028 p1029 p1030 v0
      have hn79 := ref32 p1027 p1028 p1029 p1030 v0
      have hn80 := ref33 p1027 p1028 p1029 p1030 v0
      rw [op_free hn77 hn78 hn79 hn80]
      have hn81 := ref34 p1027 p1028 p1029 p1030 v0
      have hn82 := ref35 p1027 p1028 p1029 p1030 v0
      have hn83 := ref36 p1027 p1028 p1029 p1030 v0
      have hn84 := ref37 p1027 p1028 p1029 p1030 v0
      rw [op_free hn81 hn82 hn83 hn84]
      rw [op_c1 (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029))) v0 p1028]
    by_cases hm85 : c4 v1 p1015
    · obtain ⟨p1031, p1032, ea86, eb87⟩ := c4_elim hm85
      have e88 := (ea86).symm
      subst e88
      have e89 := (eb87).symm
      subst e89
      rw [op_c4 p1031 p1032 hm18 hm51 hm68]
      have hn90 := ref38 v0 p1031 p1032
      have hn91 := ref39 v0 p1031 p1032
      have hn92 := ref40 v0 p1031 p1032
      have hn93 := ref41 v0 p1031 p1032
      rw [op_free hn90 hn91 hn92 hn93]
      have hn94 := ref42 p1031 p1032 v0
      have hn95 := ref43 p1031 p1032 v0
      have hn96 := ref44 p1031 p1032 v0
      have hn97 := ref45 p1031 p1032 v0
      rw [op_free hn94 hn95 hn96 hn97]
      have hn98 := ref46 p1031 p1032 v0
      have hn99 := ref47 p1031 p1032 v0
      have hn100 := ref48 p1031 p1032 v0
      have hn101 := ref49 p1031 p1032 v0
      rw [op_free hn98 hn99 hn100 hn101]
      rw [op_c1 (node p1031 (node p1031 (node (node (node (node p1031 p1031) p1032) (node (node p1031 p1031) p1032)) (node (node p1031 p1031) p1032)))) v0 (node (node p1031 p1031) p1032)]
    rw [op_free hm18 hm51 hm68 hm85]
    have hn102 := ref50 v0 v1 p1015
    have hn103 := ref51 v0 v1 p1015
    have hn104 := ref52 v0 v1 p1015
    have hn105 := ref53 v0 v1 p1015
    rw [op_free hn102 hn103 hn104 hn105]
    have hn106 := ref54 v1 v0 p1015
    have hn107 := ref55 v1 v0 p1015
    have hn108 := ref56 v1 v0 p1015
    have hn109 := ref57 v1 v0 p1015
    rw [op_free hn106 hn107 hn108 hn109]
    have hn110 := ref58 v1 v0 p1015
    have hn111 := ref59 v1 v0 p1015
    have hn112 := ref60 v1 v0 p1015
    have hn113 := ref61 v1 v0 p1015
    rw [op_free hn110 hn111 hn112 hn113]
    rw [op_c1 v1 v0 (node v1 p1015)]
  by_cases hm114 : c2 v3 v2
  · obtain ⟨p1033, p1034, p1035, p1036, ea115, eb116⟩ := c2_elim hm114
    have e117 := (ea115).symm
    subst e117
    have e118 := (eb116).symm
    subst e118
    rw [op_c2 p1033 p1034 p1035 p1036 hm13]
    by_cases hm119 : c1 v1 p1035
    · obtain ⟨p1037, p1038, p1039, ea120, eb121⟩ := c1_elim hm119
      have e122 := (ea120).symm
      subst e122
      have e123 := eb121
      subst e123
      rw [op_c1 p1035 p1038 p1039]
      have hn124 := ref5 v0 p1038
      have hn125 := ref6 v0 p1038
      have hn126 := ref7 v0 p1038
      have hn127 := ref8 v0 p1038
      rw [op_free hn124 hn125 hn126 hn127]
      by_cases hm128 : c1 (node (node p1035 (node (node p1038 p1038) p1039)) p1035) (node (node v0 v0) p1038)
      · obtain ⟨p1040, p1041, p1042, ea129, eb130⟩ := c1_elim hm128
        have e131 := Tr.node.inj ea129
        have e132 := Tr.node.inj e131.1
        have e133 := e132.1
        subst e133
        have e134 := Tr.node.inj e132.2
        have e135 := Tr.node.inj e134.1
        have e136 := e135.1
        subst e136
        have e137 := e134.2
        subst e137
        have e138 := eb130
        subst e138
        rw [op_c1 (node (node v0 v0) p1038) p1038 p1039]
        have hn139 := ref9 p1038 v0 p1039
        have hn140 := ref10 p1038 v0 p1039
        have hn141 := ref11 p1038 v0 p1039
        have hn142 := ref12 p1038 v0 p1039
        rw [op_free hn139 hn140 hn141 hn142]
        have hn143 := ref13 p1038 v0 p1039
        have hn144 := ref14 p1038 v0 p1039
        rw [op_c3 p1038 v0 p1038 p1039 hn143 hn144]
      have hn145 := ref15 p1035 p1038 p1039 v0
      have hn146 := ref16 p1035 p1038 p1039 v0
      have hn147 := ref17 p1035 p1038 p1039 v0
      rw [op_free hm128 hn145 hn146 hn147]
      have hn148 := ref18 p1035 p1038 p1039 v0
      have hn149 := ref19 p1035 p1038 p1039 v0
      have hn150 := ref20 p1035 p1038 p1039 v0
      have hn151 := ref21 p1035 p1038 p1039 v0
      rw [op_free hn148 hn149 hn150 hn151]
      rw [op_c1 (node (node p1035 (node (node p1038 p1038) p1039)) p1035) v0 p1038]
    by_cases hm152 : c2 v1 p1035
    · obtain ⟨p1043, p1044, p1045, p1046, ea153, eb154⟩ := c2_elim hm152
      have e155 := (ea153).symm
      subst e155
      have e156 := (eb154).symm
      subst e156
      rw [op_c2 p1043 p1044 p1045 p1046 hm119]
      have hn157 := ref5 v0 p1045
      have hn158 := ref6 v0 p1045
      have hn159 := ref7 v0 p1045
      have hn160 := ref8 v0 p1045
      rw [op_free hn157 hn158 hn159 hn160]
      have hn161 := ref22 p1043 p1044 p1045 p1046 v0
      have hn162 := ref23 p1043 p1044 p1045 p1046 v0
      have hn163 := ref24 p1043 p1044 p1045 p1046 v0
      have hn164 := ref25 p1043 p1044 p1045 p1046 v0
      rw [op_free hn161 hn162 hn163 hn164]
      have hn165 := ref26 p1043 p1044 p1045 p1046 v0
      have hn166 := ref27 p1043 p1044 p1045 p1046 v0
      have hn167 := ref28 p1043 p1044 p1045 p1046 v0
      have hn168 := ref29 p1043 p1044 p1045 p1046 v0
      rw [op_free hn165 hn166 hn167 hn168]
      rw [op_c1 (node p1043 (node p1044 (node (node p1045 p1045) (node (node p1043 p1043) (node (node p1044 p1044) p1046))))) v0 p1045]
    by_cases hm169 : c3 v1 p1035
    · obtain ⟨p1047, p1048, p1049, p1050, ea170, eb171⟩ := c3_elim hm169
      have e172 := (ea170).symm
      subst e172
      have e173 := (eb171).symm
      subst e173
      rw [op_c3 p1047 p1048 p1049 p1050 hm119 hm152]
      have hn174 := ref5 v0 p1048
      have hn175 := ref6 v0 p1048
      have hn176 := ref7 v0 p1048
      have hn177 := ref8 v0 p1048
      rw [op_free hn174 hn175 hn176 hn177]
      have hn178 := ref30 p1047 p1048 p1049 p1050 v0
      have hn179 := ref31 p1047 p1048 p1049 p1050 v0
      have hn180 := ref32 p1047 p1048 p1049 p1050 v0
      have hn181 := ref33 p1047 p1048 p1049 p1050 v0
      rw [op_free hn178 hn179 hn180 hn181]
      have hn182 := ref34 p1047 p1048 p1049 p1050 v0
      have hn183 := ref35 p1047 p1048 p1049 p1050 v0
      have hn184 := ref36 p1047 p1048 p1049 p1050 v0
      have hn185 := ref37 p1047 p1048 p1049 p1050 v0
      rw [op_free hn182 hn183 hn184 hn185]
      rw [op_c1 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049))) v0 p1048]
    by_cases hm186 : c4 v1 p1035
    · obtain ⟨p1051, p1052, ea187, eb188⟩ := c4_elim hm186
      have e189 := (ea187).symm
      subst e189
      have e190 := (eb188).symm
      subst e190
      rw [op_c4 p1051 p1052 hm119 hm152 hm169]
      have hn191 := ref38 v0 p1051 p1052
      have hn192 := ref39 v0 p1051 p1052
      have hn193 := ref40 v0 p1051 p1052
      have hn194 := ref41 v0 p1051 p1052
      rw [op_free hn191 hn192 hn193 hn194]
      have hn195 := ref42 p1051 p1052 v0
      have hn196 := ref43 p1051 p1052 v0
      have hn197 := ref44 p1051 p1052 v0
      have hn198 := ref45 p1051 p1052 v0
      rw [op_free hn195 hn196 hn197 hn198]
      have hn199 := ref46 p1051 p1052 v0
      have hn200 := ref47 p1051 p1052 v0
      have hn201 := ref48 p1051 p1052 v0
      have hn202 := ref49 p1051 p1052 v0
      rw [op_free hn199 hn200 hn201 hn202]
      rw [op_c1 (node p1051 (node p1051 (node (node (node (node p1051 p1051) p1052) (node (node p1051 p1051) p1052)) (node (node p1051 p1051) p1052)))) v0 (node (node p1051 p1051) p1052)]
    rw [op_free hm119 hm152 hm169 hm186]
    have hn203 := ref50 v0 v1 p1035
    have hn204 := ref51 v0 v1 p1035
    have hn205 := ref52 v0 v1 p1035
    have hn206 := ref53 v0 v1 p1035
    rw [op_free hn203 hn204 hn205 hn206]
    have hn207 := ref54 v1 v0 p1035
    have hn208 := ref55 v1 v0 p1035
    have hn209 := ref56 v1 v0 p1035
    have hn210 := ref57 v1 v0 p1035
    rw [op_free hn207 hn208 hn209 hn210]
    have hn211 := ref58 v1 v0 p1035
    have hn212 := ref59 v1 v0 p1035
    have hn213 := ref60 v1 v0 p1035
    have hn214 := ref61 v1 v0 p1035
    rw [op_free hn211 hn212 hn213 hn214]
    rw [op_c1 v1 v0 (node v1 p1035)]
  by_cases hm215 : c3 v3 v2
  · obtain ⟨p1053, p1054, p1055, p1056, ea216, eb217⟩ := c3_elim hm215
    have e218 := (ea216).symm
    subst e218
    have e219 := (eb217).symm
    subst e219
    rw [op_c3 p1053 p1054 p1055 p1056 hm13 hm114]
    by_cases hm220 : c1 v1 p1054
    · obtain ⟨p1057, p1058, p1059, ea221, eb222⟩ := c1_elim hm220
      have e223 := (ea221).symm
      subst e223
      have e224 := eb222
      subst e224
      rw [op_c1 p1054 p1058 p1059]
      have hn225 := ref5 v0 p1058
      have hn226 := ref6 v0 p1058
      have hn227 := ref7 v0 p1058
      have hn228 := ref8 v0 p1058
      rw [op_free hn225 hn226 hn227 hn228]
      by_cases hm229 : c1 (node (node p1054 (node (node p1058 p1058) p1059)) p1054) (node (node v0 v0) p1058)
      · obtain ⟨p1060, p1061, p1062, ea230, eb231⟩ := c1_elim hm229
        have e232 := Tr.node.inj ea230
        have e233 := Tr.node.inj e232.1
        have e234 := e233.1
        subst e234
        have e235 := Tr.node.inj e233.2
        have e236 := Tr.node.inj e235.1
        have e237 := e236.1
        subst e237
        have e238 := e235.2
        subst e238
        have e239 := eb231
        subst e239
        rw [op_c1 (node (node v0 v0) p1058) p1058 p1059]
        have hn240 := ref9 p1058 v0 p1059
        have hn241 := ref10 p1058 v0 p1059
        have hn242 := ref11 p1058 v0 p1059
        have hn243 := ref12 p1058 v0 p1059
        rw [op_free hn240 hn241 hn242 hn243]
        have hn244 := ref13 p1058 v0 p1059
        have hn245 := ref14 p1058 v0 p1059
        rw [op_c3 p1058 v0 p1058 p1059 hn244 hn245]
      have hn246 := ref15 p1054 p1058 p1059 v0
      have hn247 := ref16 p1054 p1058 p1059 v0
      have hn248 := ref17 p1054 p1058 p1059 v0
      rw [op_free hm229 hn246 hn247 hn248]
      have hn249 := ref18 p1054 p1058 p1059 v0
      have hn250 := ref19 p1054 p1058 p1059 v0
      have hn251 := ref20 p1054 p1058 p1059 v0
      have hn252 := ref21 p1054 p1058 p1059 v0
      rw [op_free hn249 hn250 hn251 hn252]
      rw [op_c1 (node (node p1054 (node (node p1058 p1058) p1059)) p1054) v0 p1058]
    by_cases hm253 : c2 v1 p1054
    · obtain ⟨p1063, p1064, p1065, p1066, ea254, eb255⟩ := c2_elim hm253
      have e256 := (ea254).symm
      subst e256
      have e257 := (eb255).symm
      subst e257
      rw [op_c2 p1063 p1064 p1065 p1066 hm220]
      have hn258 := ref5 v0 p1065
      have hn259 := ref6 v0 p1065
      have hn260 := ref7 v0 p1065
      have hn261 := ref8 v0 p1065
      rw [op_free hn258 hn259 hn260 hn261]
      have hn262 := ref22 p1063 p1064 p1065 p1066 v0
      have hn263 := ref23 p1063 p1064 p1065 p1066 v0
      have hn264 := ref24 p1063 p1064 p1065 p1066 v0
      have hn265 := ref25 p1063 p1064 p1065 p1066 v0
      rw [op_free hn262 hn263 hn264 hn265]
      have hn266 := ref26 p1063 p1064 p1065 p1066 v0
      have hn267 := ref27 p1063 p1064 p1065 p1066 v0
      have hn268 := ref28 p1063 p1064 p1065 p1066 v0
      have hn269 := ref29 p1063 p1064 p1065 p1066 v0
      rw [op_free hn266 hn267 hn268 hn269]
      rw [op_c1 (node p1063 (node p1064 (node (node p1065 p1065) (node (node p1063 p1063) (node (node p1064 p1064) p1066))))) v0 p1065]
    by_cases hm270 : c3 v1 p1054
    · obtain ⟨p1067, p1068, p1069, p1070, ea271, eb272⟩ := c3_elim hm270
      have e273 := (ea271).symm
      subst e273
      have e274 := (eb272).symm
      subst e274
      rw [op_c3 p1067 p1068 p1069 p1070 hm220 hm253]
      have hn275 := ref5 v0 p1068
      have hn276 := ref6 v0 p1068
      have hn277 := ref7 v0 p1068
      have hn278 := ref8 v0 p1068
      rw [op_free hn275 hn276 hn277 hn278]
      have hn279 := ref30 p1067 p1068 p1069 p1070 v0
      have hn280 := ref31 p1067 p1068 p1069 p1070 v0
      have hn281 := ref32 p1067 p1068 p1069 p1070 v0
      have hn282 := ref33 p1067 p1068 p1069 p1070 v0
      rw [op_free hn279 hn280 hn281 hn282]
      have hn283 := ref34 p1067 p1068 p1069 p1070 v0
      have hn284 := ref35 p1067 p1068 p1069 p1070 v0
      have hn285 := ref36 p1067 p1068 p1069 p1070 v0
      have hn286 := ref37 p1067 p1068 p1069 p1070 v0
      rw [op_free hn283 hn284 hn285 hn286]
      rw [op_c1 (node p1067 (node (node (node (node p1068 p1068) p1069) (node (node p1067 p1067) p1070)) (node (node p1068 p1068) p1069))) v0 p1068]
    by_cases hm287 : c4 v1 p1054
    · obtain ⟨p1071, p1072, ea288, eb289⟩ := c4_elim hm287
      have e290 := (ea288).symm
      subst e290
      have e291 := (eb289).symm
      subst e291
      rw [op_c4 p1071 p1072 hm220 hm253 hm270]
      have hn292 := ref38 v0 p1071 p1072
      have hn293 := ref39 v0 p1071 p1072
      have hn294 := ref40 v0 p1071 p1072
      have hn295 := ref41 v0 p1071 p1072
      rw [op_free hn292 hn293 hn294 hn295]
      have hn296 := ref42 p1071 p1072 v0
      have hn297 := ref43 p1071 p1072 v0
      have hn298 := ref44 p1071 p1072 v0
      have hn299 := ref45 p1071 p1072 v0
      rw [op_free hn296 hn297 hn298 hn299]
      have hn300 := ref46 p1071 p1072 v0
      have hn301 := ref47 p1071 p1072 v0
      have hn302 := ref48 p1071 p1072 v0
      have hn303 := ref49 p1071 p1072 v0
      rw [op_free hn300 hn301 hn302 hn303]
      rw [op_c1 (node p1071 (node p1071 (node (node (node (node p1071 p1071) p1072) (node (node p1071 p1071) p1072)) (node (node p1071 p1071) p1072)))) v0 (node (node p1071 p1071) p1072)]
    rw [op_free hm220 hm253 hm270 hm287]
    have hn304 := ref50 v0 v1 p1054
    have hn305 := ref51 v0 v1 p1054
    have hn306 := ref52 v0 v1 p1054
    have hn307 := ref53 v0 v1 p1054
    rw [op_free hn304 hn305 hn306 hn307]
    have hn308 := ref54 v1 v0 p1054
    have hn309 := ref55 v1 v0 p1054
    have hn310 := ref56 v1 v0 p1054
    have hn311 := ref57 v1 v0 p1054
    rw [op_free hn308 hn309 hn310 hn311]
    have hn312 := ref58 v1 v0 p1054
    have hn313 := ref59 v1 v0 p1054
    have hn314 := ref60 v1 v0 p1054
    have hn315 := ref61 v1 v0 p1054
    rw [op_free hn312 hn313 hn314 hn315]
    rw [op_c1 v1 v0 (node v1 p1054)]
  by_cases hm316 : c4 v3 v2
  · obtain ⟨p1073, p1074, ea317, eb318⟩ := c4_elim hm316
    have e319 := (ea317).symm
    subst e319
    have e320 := (eb318).symm
    subst e320
    rw [op_c4 p1073 p1074 hm13 hm114 hm215]
    by_cases hm321 : c1 v1 (node (node p1073 p1073) p1074)
    · obtain ⟨p1075, p1076, p1077, ea322, eb323⟩ := c1_elim hm321
      have e324 := (ea322).symm
      subst e324
      have e325 := eb323
      subst e325
      rw [op_c1 (node (node p1073 p1073) p1074) p1076 p1077]
      have hn326 := ref5 v0 p1076
      have hn327 := ref6 v0 p1076
      have hn328 := ref7 v0 p1076
      have hn329 := ref8 v0 p1076
      rw [op_free hn326 hn327 hn328 hn329]
      by_cases hm330 : c1 (node (node (node (node p1073 p1073) p1074) (node (node p1076 p1076) p1077)) (node (node p1073 p1073) p1074)) (node (node v0 v0) p1076)
      · obtain ⟨p1078, p1079, p1080, ea331, eb332⟩ := c1_elim hm330
        have e333 := Tr.node.inj ea331
        have e334 := Tr.node.inj e333.1
        have e335 := e334.1
        subst e335
        have e336 := Tr.node.inj e334.2
        have e337 := Tr.node.inj e336.1
        have e338 := e337.1
        subst e338
        have e339 := e336.2
        subst e339
        have e340 := Tr.node.inj eb332
        have e341 := Tr.node.inj e340.1
        have e342 := e341.1
        subst e342
        have e343 := (e340.2).symm
        subst e343
        rw [op_c1 (node (node v0 v0) p1074) p1074 p1077]
        have hn344 := ref9 p1074 v0 p1077
        have hn345 := ref10 p1074 v0 p1077
        have hn346 := ref11 p1074 v0 p1077
        have hn347 := ref12 p1074 v0 p1077
        rw [op_free hn344 hn345 hn346 hn347]
        have hn348 := ref13 p1074 v0 p1077
        have hn349 := ref14 p1074 v0 p1077
        rw [op_c3 p1074 v0 p1074 p1077 hn348 hn349]
      have hn350 := ref62 p1073 p1074 p1076 p1077 v0
      have hn351 := ref63 p1073 p1074 p1076 p1077 v0
      have hn352 := ref64 p1073 p1074 p1076 p1077 v0
      rw [op_free hm330 hn350 hn351 hn352]
      have hn353 := ref65 p1073 p1074 p1076 p1077 v0
      have hn354 := ref66 p1073 p1074 p1076 p1077 v0
      have hn355 := ref67 p1073 p1074 p1076 p1077 v0
      have hn356 := ref68 p1073 p1074 p1076 p1077 v0
      rw [op_free hn353 hn354 hn355 hn356]
      rw [op_c1 (node (node (node (node p1073 p1073) p1074) (node (node p1076 p1076) p1077)) (node (node p1073 p1073) p1074)) v0 p1076]
    by_cases hm357 : c2 v1 (node (node p1073 p1073) p1074)
    · obtain ⟨p1081, p1082, p1083, p1084, ea358, eb359⟩ := c2_elim hm357
      have e360 := (ea358).symm
      subst e360
      have e361 := Tr.node.inj eb359
      have e362 := e361.1
      subst e362
      have e363 := (e361.2).symm
      subst e363
      rw [op_c2 p1081 (node p1073 p1073) p1083 p1084 hm321]
      have hn364 := ref5 v0 p1083
      have hn365 := ref6 v0 p1083
      have hn366 := ref7 v0 p1083
      have hn367 := ref8 v0 p1083
      rw [op_free hn364 hn365 hn366 hn367]
      have hn368 := ref69 p1081 p1073 p1083 p1084 v0
      have hn369 := ref70 p1081 p1073 p1083 p1084 v0
      have hn370 := ref71 p1081 p1073 p1083 p1084 v0
      have hn371 := ref72 p1081 p1073 p1083 p1084 v0
      rw [op_free hn368 hn369 hn370 hn371]
      have hn372 := ref73 p1081 p1073 p1083 p1084 v0
      have hn373 := ref74 p1081 p1073 p1083 p1084 v0
      have hn374 := ref75 p1081 p1073 p1083 p1084 v0
      have hn375 := ref76 p1081 p1073 p1083 p1084 v0
      rw [op_free hn372 hn373 hn374 hn375]
      rw [op_c1 (node p1081 (node (node p1073 p1073) (node (node p1083 p1083) (node (node p1081 p1081) (node (node (node p1073 p1073) (node p1073 p1073)) p1084))))) v0 p1083]
    by_cases hm376 : c3 v1 (node (node p1073 p1073) p1074)
    · obtain ⟨p1085, p1086, p1087, p1088, ea377, eb378⟩ := c3_elim hm376
      have e379 := (ea377).symm
      subst e379
      have e380 := Tr.node.inj eb378
      have e381 := Tr.node.inj e380.1
      have e382 := (e381.1).symm
      subst e382
      have e383 := Tr.node.inj e381.2
      have e384 := Tr.node.inj e383.1
      have e385 := (e384.1).symm
      subst e385
      have e386 := e383.2
      subst e386
      have e387 := (e380.2).symm
      subst e387
      rw [op_c3 p1085 p1085 p1087 p1087 hm321 hm357]
      have hn388 := ref5 v0 p1085
      have hn389 := ref6 v0 p1085
      have hn390 := ref7 v0 p1085
      have hn391 := ref8 v0 p1085
      rw [op_free hn388 hn389 hn390 hn391]
      have hn392 := ref77 p1085 p1087 v0
      have hn393 := ref78 p1085 p1087 v0
      have hn394 := ref79 p1085 p1087 v0
      have hn395 := ref80 p1085 p1087 v0
      rw [op_free hn392 hn393 hn394 hn395]
      have hn396 := ref81 p1085 p1087 v0
      have hn397 := ref82 p1085 p1087 v0
      have hn398 := ref83 p1085 p1087 v0
      have hn399 := ref84 p1085 p1087 v0
      rw [op_free hn396 hn397 hn398 hn399]
      rw [op_c1 (node p1085 (node (node (node (node p1085 p1085) p1087) (node (node p1085 p1085) p1087)) (node (node p1085 p1085) p1087))) v0 p1085]
    by_cases hm400 : c4 v1 (node (node p1073 p1073) p1074)
    · obtain ⟨p1089, p1090, ea401, eb402⟩ := c4_elim hm400
      have e403 := (ea401).symm
      subst e403
      have e404 := Tr.node.inj eb402
      have e405 := e404.1
      subst e405
      have e406 := (e404.2).symm
      subst e406
      rw [op_c4 (node p1073 p1073) p1090 hm321 hm357 hm376]
      have hn407 := ref85 v0 p1073 p1090
      have hn408 := ref86 v0 p1073 p1090
      have hn409 := ref87 v0 p1073 p1090
      have hn410 := ref88 v0 p1073 p1090
      rw [op_free hn407 hn408 hn409 hn410]
      have hn411 := ref89 p1073 p1090 v0
      have hn412 := ref90 p1073 p1090 v0
      have hn413 := ref91 p1073 p1090 v0
      have hn414 := ref92 p1073 p1090 v0
      rw [op_free hn411 hn412 hn413 hn414]
      have hn415 := ref93 p1073 p1090 v0
      have hn416 := ref94 p1073 p1090 v0
      have hn417 := ref95 p1073 p1090 v0
      have hn418 := ref96 p1073 p1090 v0
      rw [op_free hn415 hn416 hn417 hn418]
      rw [op_c1 (node (node p1073 p1073) (node (node p1073 p1073) (node (node (node (node (node p1073 p1073) (node p1073 p1073)) p1090) (node (node (node p1073 p1073) (node p1073 p1073)) p1090)) (node (node (node p1073 p1073) (node p1073 p1073)) p1090)))) v0 (node (node (node p1073 p1073) (node p1073 p1073)) p1090)]
    rw [op_free hm321 hm357 hm376 hm400]
    have hn419 := ref97 v0 v1 p1073 p1074
    have hn420 := ref98 v0 v1 p1073 p1074
    have hn421 := ref99 v0 v1 p1073 p1074
    have hn422 := ref100 v0 v1 p1073 p1074
    rw [op_free hn419 hn420 hn421 hn422]
    have hn423 := ref101 v1 v0 p1073 p1074
    have hn424 := ref102 v1 v0 p1073 p1074
    have hn425 := ref103 v1 v0 p1073 p1074
    have hn426 := ref104 v1 v0 p1073 p1074
    rw [op_free hn423 hn424 hn425 hn426]
    have hn427 := ref105 v1 v0 p1073 p1074
    have hn428 := ref106 v1 v0 p1073 p1074
    have hn429 := ref107 v1 v0 p1073 p1074
    have hn430 := ref108 v1 v0 p1073 p1074
    rw [op_free hn427 hn428 hn429 hn430]
    rw [op_c1 v1 v0 (node v1 (node (node p1073 p1073) p1074))]
  rw [op_free hm13 hm114 hm215 hm316]
  by_cases hm431 : c1 v1 (node v3 v2)
  · obtain ⟨p1091, p1092, p1093, ea432, eb433⟩ := c1_elim hm431
    have e434 := (ea432).symm
    subst e434
    have e435 := eb433
    subst e435
    rw [op_c1 (node v3 v2) p1092 p1093]
    have hn436 := ref5 v0 p1092
    have hn437 := ref6 v0 p1092
    have hn438 := ref7 v0 p1092
    have hn439 := ref8 v0 p1092
    rw [op_free hn436 hn437 hn438 hn439]
    by_cases hm440 : c1 (node (node (node v3 v2) (node (node p1092 p1092) p1093)) (node v3 v2)) (node (node v0 v0) p1092)
    · obtain ⟨p1094, p1095, p1096, ea441, eb442⟩ := c1_elim hm440
      have e443 := Tr.node.inj ea441
      have e444 := Tr.node.inj e443.1
      have e445 := e444.1
      subst e445
      have e446 := Tr.node.inj e444.2
      have e447 := Tr.node.inj e446.1
      have e448 := e447.1
      subst e448
      have e449 := e446.2
      subst e449
      have e450 := Tr.node.inj eb442
      have e451 := e450.1
      subst e451
      have e452 := (e450.2).symm
      subst e452
      rw [op_c1 (node (node v0 v0) v2) v2 p1093]
      have hn453 := ref9 v2 v0 p1093
      have hn454 := ref10 v2 v0 p1093
      have hn455 := ref11 v2 v0 p1093
      have hn456 := ref12 v2 v0 p1093
      rw [op_free hn453 hn454 hn455 hn456]
      have hn457 := ref13 v2 v0 p1093
      have hn458 := ref14 v2 v0 p1093
      rw [op_c3 v2 v0 v2 p1093 hn457 hn458]
    have hn459 := ref109 v3 v2 p1092 p1093 v0
    have hn460 := ref110 v3 v2 p1092 p1093 v0
    have hn461 := ref111 v3 v2 p1092 p1093 v0
    rw [op_free hm440 hn459 hn460 hn461]
    have hn462 := ref112 v3 v2 p1092 p1093 v0
    have hn463 := ref113 v3 v2 p1092 p1093 v0
    have hn464 := ref114 v3 v2 p1092 p1093 v0
    have hn465 := ref115 v3 v2 p1092 p1093 v0
    rw [op_free hn462 hn463 hn464 hn465]
    rw [op_c1 (node (node (node v3 v2) (node (node p1092 p1092) p1093)) (node v3 v2)) v0 p1092]
  by_cases hm466 : c2 v1 (node v3 v2)
  · obtain ⟨p1097, p1098, p1099, p1100, ea467, eb468⟩ := c2_elim hm466
    have e469 := (ea467).symm
    subst e469
    have e470 := Tr.node.inj eb468
    have e471 := e470.1
    subst e471
    have e472 := (e470.2).symm
    subst e472
    rw [op_c2 p1097 v3 p1099 p1100 hm431]
    have hn473 := ref5 v0 p1099
    have hn474 := ref6 v0 p1099
    have hn475 := ref7 v0 p1099
    have hn476 := ref8 v0 p1099
    rw [op_free hn473 hn474 hn475 hn476]
    have hn477 := ref22 p1097 v3 p1099 p1100 v0
    have hn478 := ref23 p1097 v3 p1099 p1100 v0
    have hn479 := ref24 p1097 v3 p1099 p1100 v0
    have hn480 := ref25 p1097 v3 p1099 p1100 v0
    rw [op_free hn477 hn478 hn479 hn480]
    have hn481 := ref26 p1097 v3 p1099 p1100 v0
    have hn482 := ref27 p1097 v3 p1099 p1100 v0
    have hn483 := ref28 p1097 v3 p1099 p1100 v0
    have hn484 := ref29 p1097 v3 p1099 p1100 v0
    rw [op_free hn481 hn482 hn483 hn484]
    rw [op_c1 (node p1097 (node v3 (node (node p1099 p1099) (node (node p1097 p1097) (node (node v3 v3) p1100))))) v0 p1099]
  by_cases hm485 : c3 v1 (node v3 v2)
  · obtain ⟨p1101, p1102, p1103, p1104, ea486, eb487⟩ := c3_elim hm485
    have e488 := (ea486).symm
    subst e488
    have e489 := Tr.node.inj eb487
    have e490 := (e489.1).symm
    subst e490
    have e491 := (e489.2).symm
    subst e491
    rw [op_c3 p1101 p1102 p1103 p1104 hm431 hm466]
    have hn492 := ref5 v0 p1102
    have hn493 := ref6 v0 p1102
    have hn494 := ref7 v0 p1102
    have hn495 := ref8 v0 p1102
    rw [op_free hn492 hn493 hn494 hn495]
    have hn496 := ref30 p1101 p1102 p1103 p1104 v0
    have hn497 := ref31 p1101 p1102 p1103 p1104 v0
    have hn498 := ref32 p1101 p1102 p1103 p1104 v0
    have hn499 := ref33 p1101 p1102 p1103 p1104 v0
    rw [op_free hn496 hn497 hn498 hn499]
    have hn500 := ref34 p1101 p1102 p1103 p1104 v0
    have hn501 := ref35 p1101 p1102 p1103 p1104 v0
    have hn502 := ref36 p1101 p1102 p1103 p1104 v0
    have hn503 := ref37 p1101 p1102 p1103 p1104 v0
    rw [op_free hn500 hn501 hn502 hn503]
    rw [op_c1 (node p1101 (node (node (node (node p1102 p1102) p1103) (node (node p1101 p1101) p1104)) (node (node p1102 p1102) p1103))) v0 p1102]
  by_cases hm504 : c4 v1 (node v3 v2)
  · obtain ⟨p1105, p1106, ea505, eb506⟩ := c4_elim hm504
    have e507 := (ea505).symm
    subst e507
    have e508 := Tr.node.inj eb506
    have e509 := e508.1
    subst e509
    have e510 := (e508.2).symm
    subst e510
    rw [op_c4 v3 p1106 hm431 hm466 hm485]
    have hn511 := ref38 v0 v3 p1106
    have hn512 := ref39 v0 v3 p1106
    have hn513 := ref40 v0 v3 p1106
    have hn514 := ref41 v0 v3 p1106
    rw [op_free hn511 hn512 hn513 hn514]
    have hn515 := ref42 v3 p1106 v0
    have hn516 := ref43 v3 p1106 v0
    have hn517 := ref44 v3 p1106 v0
    have hn518 := ref45 v3 p1106 v0
    rw [op_free hn515 hn516 hn517 hn518]
    have hn519 := ref46 v3 p1106 v0
    have hn520 := ref47 v3 p1106 v0
    have hn521 := ref48 v3 p1106 v0
    have hn522 := ref49 v3 p1106 v0
    rw [op_free hn519 hn520 hn521 hn522]
    rw [op_c1 (node v3 (node v3 (node (node (node (node v3 v3) p1106) (node (node v3 v3) p1106)) (node (node v3 v3) p1106)))) v0 (node (node v3 v3) p1106)]
  rw [op_free hm431 hm466 hm485 hm504]
  have hn523 := ref116 v0 v1 v3 v2
  have hn524 := ref117 v0 v1 v3 v2
  have hn525 := ref118 v0 v1 v3 v2
  have hn526 := ref119 v0 v1 v3 v2
  rw [op_free hn523 hn524 hn525 hn526]
  have hn527 := ref120 v1 v0 v3 v2
  have hn528 := ref121 v1 v0 v3 v2
  have hn529 := ref122 v1 v0 v3 v2
  have hn530 := ref123 v1 v0 v3 v2
  rw [op_free hn527 hn528 hn529 hn530]
  have hn531 := ref124 v1 v0 v3 v2
  have hn532 := ref125 v1 v0 v3 v2
  have hn533 := ref126 v1 v0 v3 v2
  have hn534 := ref127 v1 v0 v3 v2
  rw [op_free hn531 hn532 hn533 hn534]
  rw [op_c1 v1 v0 (node v1 (node v3 v2))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v1 (mop v3 v2)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*((((z*w)*y)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f v1 (f (f (f (f v2 v3) v1) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Afb715dea55

#print axioms MDLab.TM10.Afb715dea55.model
