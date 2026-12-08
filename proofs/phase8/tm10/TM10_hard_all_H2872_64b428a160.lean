/-!
# A term model for  x = y*(y*((((x*(z*w))*y)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A64b428a160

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

theorem ref303 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2 := by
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

theorem ref304 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref305 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2 := by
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

theorem ref306 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref307 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1) := by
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
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref308 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref309 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref310 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref311 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref312 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref313 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref314 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v3)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref315 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) v1 := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref316 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref317 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) v1 := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref318 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref319 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref320 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref321 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2) := by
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

theorem ref322 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref323 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref324 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref325 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref326 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref327 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) v0 := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref328 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref329 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) v0 := by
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
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref330 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) v0 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref331 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref332 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1) := by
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

theorem ref333 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1) := by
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
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref334 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref335 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref336 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref337 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref338 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref339 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref340 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref341 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref342 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref343 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref344 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref345 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref346 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref347 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref348 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref349 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref350 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref351 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node v2 v0) := by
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

theorem ref352 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref353 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node v2 v0) := by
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

theorem ref354 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref355 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref356 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1)) := by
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

theorem ref357 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1)) := by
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
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := e8.2
  subst e11
  have e12 := Tr.node.inj e2.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref358 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1)) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref359 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref360 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1))) v0 := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref361 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := e9.2
  subst e12
  have e13 := Tr.node.inj e3.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref362 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node v0 v1))) v0 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref363 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) v4 := by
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

theorem ref364 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) v4 := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref365 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref366 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref367 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1) := by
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

theorem ref368 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref369 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref370 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref371 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref372 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref373 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref374 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5)))) (node v3 (node (node v0 v0) (node (node (node v4 v4) (node v4 v4)) (node (node v3 v3) v5))))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref375 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v2 := by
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

theorem ref376 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v2 := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref377 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref378 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref379 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref380 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2) := by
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

theorem ref381 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2) := by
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

theorem ref382 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2) := by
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

theorem ref383 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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

theorem ref384 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref385 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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

theorem ref386 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref387 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v1 := by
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

theorem ref388 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v1 := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref389 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref390 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6)))) (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v0 v0) v6))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref391 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref392 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1) := by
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

theorem ref393 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1) := by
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

theorem ref394 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref395 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref396 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref397 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref398 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6)))) (node v4 (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v5 v5) (node v5 v5)) (node (node v4 v4) v6))))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref399 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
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

theorem ref400 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref401 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref402 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4)))) (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v3 v3) (node v3 v3)) (node (node v0 v0) v4))))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref403 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref404 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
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

theorem ref405 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref406 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1)) := by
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

theorem ref407 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref408 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref409 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref410 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4)))) (node v2 (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v3 v3) (node v3 v3)) (node (node v2 v2) v4))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref411 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node v4 v1) := by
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

theorem ref412 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node v4 v1) := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref413 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref414 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node v4 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref415 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref416 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2)) := by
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

theorem ref417 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2)) := by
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

theorem ref418 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2)) := by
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

theorem ref419 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref420 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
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

theorem ref421 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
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

theorem ref422 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node (node v3 v3) (node v3 v3)) (node (node v1 v1) v4))))) (node v0 v2))) v0 := by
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

theorem ref423 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) v4 := by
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

theorem ref424 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) v4 := by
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

theorem ref425 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) v4 := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref426 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) v4 := by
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

theorem ref427 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1) := by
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

theorem ref428 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref429 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref430 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref431 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref432 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref433 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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
  have e10 := e9.1
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := e5.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.2
  have e18 := (e17.1).symm
  subst e18
  have e19 := e17.2
  subst e19
  have e20 := (e15.2).symm
  subst e20
  have e21 := e13.2
  subst e21
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref434 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3)) (node (node (node (node v0 v0) v3) (node (node (node v4 v4) (node v4 v4)) v5)) (node (node v0 v0) v3))) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref435 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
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

theorem ref436 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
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

theorem ref437 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref438 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4)) (node (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4))) v1 := by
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

theorem ref439 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref440 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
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

theorem ref441 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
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

theorem ref442 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2) := by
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

theorem ref443 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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

theorem ref444 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref445 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref446 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4)) (node (node (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref447 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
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

theorem ref448 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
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

theorem ref449 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref450 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4)) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4))) v0 := by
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

theorem ref451 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref452 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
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

theorem ref453 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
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

theorem ref454 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref455 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref456 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref457 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref458 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4)) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) (node (node (node v5 v5) (node v5 v5)) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref459 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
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

theorem ref460 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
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

theorem ref461 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref462 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1) := by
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

theorem ref463 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref464 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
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

theorem ref465 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref466 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1)) := by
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

theorem ref467 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref468 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref469 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref470 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2)) (node (node (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref471 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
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

theorem ref472 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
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

theorem ref473 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref474 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node v4 v0) := by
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

theorem ref475 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref476 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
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

theorem ref477 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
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
  have e9 := e8.1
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
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref478 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1)) := by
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

theorem ref479 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref480 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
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

theorem ref481 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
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
  have e10 := e9.1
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
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref482 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v3 v3) (node v3 v3)) v4)) (node (node v1 v1) v2))) (node v0 v1))) v0 := by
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

theorem ref483 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) : ¬ c4 (node (node v0 v0) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := (eb).symm
  subst e4
  exact hn (c2_intro v0 v0 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p1502) (node (node (node v0 v0) (node v0 v0)) p1502)) (node (node (node v0 v0) (node v0 v0)) p1502)))) (node (node (node (node (node v0 v0) (node v0 v0)) p1502) (node (node (node v0 v0) (node v0 v0)) p1502)) (node (node (node v0 v0) (node v0 v0)) p1502)))

theorem ref484 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref485 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref486 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref487 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref488 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref489 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref490 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref491 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3) := by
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

theorem ref492 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref493 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3)) (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref494 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3)) (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref495 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3)) (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) := by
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

theorem ref496 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) (node (node v2 v2) v3)) (node (node (node (node (node v0 v0) v1) v2) (node (node v3 v3) v4)) (node (node (node v0 v0) v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref497 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4)))) v0 := by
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

theorem ref498 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4)))) v0 := by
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
  have e12 := (e11.1).symm
  subst e12
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref499 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4)))) v0 := by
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

theorem ref500 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) v4)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref501 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref502 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3) := by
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
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := e15.1
  subst e16
  have e17 := Tr.node.inj e15.2
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref503 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3) := by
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
  have e8 := (e4.2).symm
  subst e8
  have e9 := Tr.node.inj e3.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref504 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3) := by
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
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref505 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3)) (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref506 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3)) (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref507 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3)) (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) := by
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

theorem ref508 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4)))) v3)) (node v0 (node (node (node v1 v1) v2) (node (node v3 v3) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref509 (v0 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0 := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref510 (v0 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref511 (v0 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0 := by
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

theorem ref512 (v0 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref513 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref514 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1) := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref515 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1) := by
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

theorem ref516 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref517 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1)) (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) := by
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

theorem ref518 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1)) (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref519 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1)) (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) := by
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

theorem ref520 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) (node (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))) v1)) (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node v0 v0) v2)) (node (node v1 v1) (node v1 v1)))) := by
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

theorem ref521 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref522 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) := by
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

theorem ref523 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) := by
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
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref524 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref525 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref526 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) := by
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
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref527 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref528 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref529 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref530 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) := by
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

theorem ref531 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) := by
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
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref532 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) (node (node (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2))) (node (node (node v0 v0) v1) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref533 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node (node v2 v2) v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref534 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node (node v2 v2) v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref535 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node (node v2 v2) v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref536 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node (node v2 v2) v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref537 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref538 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1))) := by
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

theorem ref539 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1))) := by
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

theorem ref540 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1))) := by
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

theorem ref541 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref542 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1)))) v0 := by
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
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref543 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1)))) v0 := by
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

theorem ref544 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node (node v2 v2) v3) v1)))) v0 := by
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

theorem ref545 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref546 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3) := by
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

theorem ref547 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref548 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3)) (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref549 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3)) (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref550 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3)) (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) := by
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

theorem ref551 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) (node (node v2 v2) v3)) (node (node (node (node v0 v1) v2) (node (node v3 v3) v4)) (node (node v0 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref552 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4)))) v0 := by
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

theorem ref553 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4)))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref554 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4)))) v0 := by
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

theorem ref555 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4))) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v3) (node v2 v3)) v4)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref556 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref557 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref558 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref559 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref560 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3)) (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref561 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3)) (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref562 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3)) (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) := by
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

theorem ref563 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) (node (node (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4)))) v3)) (node v0 (node (node v1 v2) (node (node v3 v3) (node (node v0 v0) (node (node (node v1 v2) (node v1 v2)) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref564 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2) := by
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

theorem ref565 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2) := by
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

theorem ref566 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref567 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2) := by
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

theorem ref568 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref569 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2)) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref570 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref571 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2)) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref572 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref573 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) := by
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

theorem ref574 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) := by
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
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref575 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) (node (node (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node (node v0 v1) (node v0 v1)) v2))) (node (node v0 v1) (node (node v0 v1) (node (node (node (node (node v0 v1) (node v0 v1)) v2) (node (node (node v0 v1) (node v0 v1)) v2)) (node (node (node v0 v1) (node v0 v1)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref576 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref577 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref578 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref579 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 v3) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref580 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref581 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1))) := by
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

theorem ref582 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1))) := by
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

theorem ref583 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1))) := by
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

theorem ref584 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref585 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1)))) v0 := by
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
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref586 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1)))) v0 := by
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

theorem ref587 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node v2 v3) v1)))) v0 := by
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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op (op v3 v2) v0)))) v1) v1) := by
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
  by_cases hm489 : c2 v3 v2
  · obtain ⟨p1101, p1102, p1103, p1104, ea490, eb491⟩ := c2_elim hm489
    have e492 := (ea490).symm
    subst e492
    have e493 := (eb491).symm
    subst e493
    rw [op_c2 p1101 p1102 p1103 p1104 hm13]
    by_cases hm494 : c1 p1103 v0
    · obtain ⟨p1105, p1106, p1107, ea495, eb496⟩ := c1_elim hm494
      have e497 := (ea495).symm
      subst e497
      have e498 := eb496
      subst e498
      rw [op_c1 v0 p1106 p1107]
      by_cases hm499 : c1 v1 p1106
      · obtain ⟨p1108, p1109, p1110, ea500, eb501⟩ := c1_elim hm499
        have e502 := (ea500).symm
        subst e502
        have e503 := eb501
        subst e503
        rw [op_c1 p1106 p1109 p1110]
        have hn504 := ref5 v0 p1109
        have hn505 := ref6 v0 p1109
        have hn506 := ref7 v0 p1109
        have hn507 := ref8 v0 p1109
        rw [op_free hn504 hn505 hn506 hn507]
        by_cases hm508 : c1 (node (node p1106 (node (node p1109 p1109) p1110)) p1106) (node (node v0 v0) p1109)
        · obtain ⟨p1111, p1112, p1113, ea509, eb510⟩ := c1_elim hm508
          have e511 := Tr.node.inj ea509
          have e512 := Tr.node.inj e511.1
          have e513 := e512.1
          subst e513
          have e514 := Tr.node.inj e512.2
          have e515 := Tr.node.inj e514.1
          have e516 := e515.1
          subst e516
          have e517 := e514.2
          subst e517
          have e518 := eb510
          subst e518
          rw [op_c1 (node (node v0 v0) p1109) p1109 p1110]
          have hn519 := ref9 p1109 v0 p1110
          have hn520 := ref10 p1109 v0 p1110
          have hn521 := ref11 p1109 v0 p1110
          have hn522 := ref12 p1109 v0 p1110
          rw [op_free hn519 hn520 hn521 hn522]
          have hn523 := ref13 p1109 v0 p1110
          have hn524 := ref14 p1109 v0 p1110
          rw [op_c3 p1109 v0 p1109 p1110 hn523 hn524]
        have hn525 := ref15 p1106 p1109 p1110 v0
        have hn526 := ref16 p1106 p1109 p1110 v0
        have hn527 := ref17 p1106 p1109 p1110 v0
        rw [op_free hm508 hn525 hn526 hn527]
        have hn528 := ref18 p1106 p1109 p1110 v0
        have hn529 := ref19 p1106 p1109 p1110 v0
        have hn530 := ref20 p1106 p1109 p1110 v0
        have hn531 := ref21 p1106 p1109 p1110 v0
        rw [op_free hn528 hn529 hn530 hn531]
        rw [op_c1 (node (node p1106 (node (node p1109 p1109) p1110)) p1106) v0 p1109]
      by_cases hm532 : c2 v1 p1106
      · obtain ⟨p1114, p1115, p1116, p1117, ea533, eb534⟩ := c2_elim hm532
        have e535 := (ea533).symm
        subst e535
        have e536 := (eb534).symm
        subst e536
        rw [op_c2 p1114 p1115 p1116 p1117 hm499]
        have hn537 := ref5 v0 p1116
        have hn538 := ref6 v0 p1116
        have hn539 := ref7 v0 p1116
        have hn540 := ref8 v0 p1116
        rw [op_free hn537 hn538 hn539 hn540]
        have hn541 := ref22 p1114 p1115 p1116 p1117 v0
        have hn542 := ref23 p1114 p1115 p1116 p1117 v0
        have hn543 := ref24 p1114 p1115 p1116 p1117 v0
        have hn544 := ref25 p1114 p1115 p1116 p1117 v0
        rw [op_free hn541 hn542 hn543 hn544]
        have hn545 := ref26 p1114 p1115 p1116 p1117 v0
        have hn546 := ref27 p1114 p1115 p1116 p1117 v0
        have hn547 := ref28 p1114 p1115 p1116 p1117 v0
        have hn548 := ref29 p1114 p1115 p1116 p1117 v0
        rw [op_free hn545 hn546 hn547 hn548]
        rw [op_c1 (node p1114 (node p1115 (node (node p1116 p1116) (node (node p1114 p1114) (node (node p1115 p1115) p1117))))) v0 p1116]
      by_cases hm549 : c3 v1 p1106
      · obtain ⟨p1118, p1119, p1120, p1121, ea550, eb551⟩ := c3_elim hm549
        have e552 := (ea550).symm
        subst e552
        have e553 := (eb551).symm
        subst e553
        rw [op_c3 p1118 p1119 p1120 p1121 hm499 hm532]
        have hn554 := ref5 v0 p1119
        have hn555 := ref6 v0 p1119
        have hn556 := ref7 v0 p1119
        have hn557 := ref8 v0 p1119
        rw [op_free hn554 hn555 hn556 hn557]
        have hn558 := ref30 p1118 p1119 p1120 p1121 v0
        have hn559 := ref31 p1118 p1119 p1120 p1121 v0
        have hn560 := ref32 p1118 p1119 p1120 p1121 v0
        have hn561 := ref33 p1118 p1119 p1120 p1121 v0
        rw [op_free hn558 hn559 hn560 hn561]
        have hn562 := ref34 p1118 p1119 p1120 p1121 v0
        have hn563 := ref35 p1118 p1119 p1120 p1121 v0
        have hn564 := ref36 p1118 p1119 p1120 p1121 v0
        have hn565 := ref37 p1118 p1119 p1120 p1121 v0
        rw [op_free hn562 hn563 hn564 hn565]
        rw [op_c1 (node p1118 (node (node (node (node p1119 p1119) p1120) (node (node p1118 p1118) p1121)) (node (node p1119 p1119) p1120))) v0 p1119]
      by_cases hm566 : c4 v1 p1106
      · obtain ⟨p1122, p1123, ea567, eb568⟩ := c4_elim hm566
        have e569 := (ea567).symm
        subst e569
        have e570 := (eb568).symm
        subst e570
        rw [op_c4 p1122 p1123 hm499 hm532 hm549]
        have hn571 := ref38 v0 p1122 p1123
        have hn572 := ref39 v0 p1122 p1123
        have hn573 := ref40 v0 p1122 p1123
        have hn574 := ref41 v0 p1122 p1123
        rw [op_free hn571 hn572 hn573 hn574]
        have hn575 := ref42 p1122 p1123 v0
        have hn576 := ref43 p1122 p1123 v0
        have hn577 := ref44 p1122 p1123 v0
        have hn578 := ref45 p1122 p1123 v0
        rw [op_free hn575 hn576 hn577 hn578]
        have hn579 := ref46 p1122 p1123 v0
        have hn580 := ref47 p1122 p1123 v0
        have hn581 := ref48 p1122 p1123 v0
        have hn582 := ref49 p1122 p1123 v0
        rw [op_free hn579 hn580 hn581 hn582]
        rw [op_c1 (node p1122 (node p1122 (node (node (node (node p1122 p1122) p1123) (node (node p1122 p1122) p1123)) (node (node p1122 p1122) p1123)))) v0 (node (node p1122 p1122) p1123)]
      rw [op_free hm499 hm532 hm549 hm566]
      have hn583 := ref50 v0 v1 p1106
      have hn584 := ref51 v0 v1 p1106
      have hn585 := ref52 v0 v1 p1106
      have hn586 := ref53 v0 v1 p1106
      rw [op_free hn583 hn584 hn585 hn586]
      have hn587 := ref54 v1 v0 p1106
      have hn588 := ref55 v1 v0 p1106
      have hn589 := ref56 v1 v0 p1106
      have hn590 := ref57 v1 v0 p1106
      rw [op_free hn587 hn588 hn589 hn590]
      have hn591 := ref58 v1 v0 p1106
      have hn592 := ref59 v1 v0 p1106
      have hn593 := ref60 v1 v0 p1106
      have hn594 := ref61 v1 v0 p1106
      rw [op_free hn591 hn592 hn593 hn594]
      rw [op_c1 v1 v0 (node v1 p1106)]
    by_cases hm595 : c2 p1103 v0
    · obtain ⟨p1124, p1125, p1126, p1127, ea596, eb597⟩ := c2_elim hm595
      have e598 := (ea596).symm
      subst e598
      have e599 := (eb597).symm
      subst e599
      rw [op_c2 p1124 p1125 p1126 p1127 hm494]
      by_cases hm600 : c1 v1 p1126
      · obtain ⟨p1128, p1129, p1130, ea601, eb602⟩ := c1_elim hm600
        have e603 := (ea601).symm
        subst e603
        have e604 := eb602
        subst e604
        rw [op_c1 p1126 p1129 p1130]
        have hn605 := ref62 p1125 p1126 p1124 p1127 p1129
        have hn606 := ref63 p1125 p1126 p1124 p1127 p1129
        have hn607 := ref64 p1125 p1126 p1124 p1127 p1129
        have hn608 := ref65 p1125 p1126 p1124 p1127 p1129
        rw [op_free hn605 hn606 hn607 hn608]
        have hn609 := ref66 p1126 p1129 p1130 p1125 p1124 p1127
        have hn610 := ref67 p1126 p1129 p1130 p1125 p1124 p1127
        have hn611 := ref68 p1126 p1129 p1130 p1125 p1124 p1127
        have hn612 := ref69 p1126 p1129 p1130 p1125 p1124 p1127
        rw [op_free hn609 hn610 hn611 hn612]
        have hn613 := ref70 p1126 p1129 p1130 p1125 p1124 p1127
        have hn614 := ref71 p1126 p1129 p1130 p1125 p1124 p1127
        have hn615 := ref72 p1126 p1129 p1130 p1125 p1124 p1127
        have hn616 := ref73 p1126 p1129 p1130 p1125 p1124 p1127
        rw [op_free hn613 hn614 hn615 hn616]
        rw [op_c1 (node (node p1126 (node (node p1129 p1129) p1130)) p1126) (node p1125 (node (node p1126 p1126) (node (node p1124 p1124) (node (node p1125 p1125) p1127)))) p1129]
      by_cases hm617 : c2 v1 p1126
      · obtain ⟨p1131, p1132, p1133, p1134, ea618, eb619⟩ := c2_elim hm617
        have e620 := (ea618).symm
        subst e620
        have e621 := (eb619).symm
        subst e621
        rw [op_c2 p1131 p1132 p1133 p1134 hm600]
        have hn622 := ref74 p1125 p1132 p1133 p1131 p1134 p1124 p1127
        have hn623 := ref75 p1125 p1132 p1133 p1131 p1134 p1124 p1127
        have hn624 := ref76 p1125 p1132 p1133 p1131 p1134 p1124 p1127
        have hn625 := ref77 p1125 p1132 p1133 p1131 p1134 p1124 p1127
        rw [op_free hn622 hn623 hn624 hn625]
        have hn626 := ref78 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn627 := ref79 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn628 := ref80 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn629 := ref81 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        rw [op_free hn626 hn627 hn628 hn629]
        have hn630 := ref82 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn631 := ref83 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn632 := ref84 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        have hn633 := ref85 p1131 p1132 p1133 p1134 p1125 p1124 p1127
        rw [op_free hn630 hn631 hn632 hn633]
        rw [op_c1 (node p1131 (node p1132 (node (node p1133 p1133) (node (node p1131 p1131) (node (node p1132 p1132) p1134))))) (node p1125 (node (node (node p1132 (node (node p1133 p1133) (node (node p1131 p1131) (node (node p1132 p1132) p1134)))) (node p1132 (node (node p1133 p1133) (node (node p1131 p1131) (node (node p1132 p1132) p1134))))) (node (node p1124 p1124) (node (node p1125 p1125) p1127)))) p1133]
      by_cases hm634 : c3 v1 p1126
      · obtain ⟨p1135, p1136, p1137, p1138, ea635, eb636⟩ := c3_elim hm634
        have e637 := (ea635).symm
        subst e637
        have e638 := (eb636).symm
        subst e638
        rw [op_c3 p1135 p1136 p1137 p1138 hm600 hm617]
        have hn639 := ref86 p1125 p1136 p1137 p1135 p1138 p1124 p1127
        have hn640 := ref87 p1125 p1136 p1137 p1135 p1138 p1124 p1127
        have hn641 := ref88 p1125 p1136 p1137 p1135 p1138 p1124 p1127
        have hn642 := ref89 p1125 p1136 p1137 p1135 p1138 p1124 p1127
        rw [op_free hn639 hn640 hn641 hn642]
        have hn643 := ref90 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn644 := ref91 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn645 := ref92 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn646 := ref93 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        rw [op_free hn643 hn644 hn645 hn646]
        have hn647 := ref94 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn648 := ref95 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn649 := ref96 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        have hn650 := ref97 p1135 p1136 p1137 p1138 p1125 p1124 p1127
        rw [op_free hn647 hn648 hn649 hn650]
        rw [op_c1 (node p1135 (node (node (node (node p1136 p1136) p1137) (node (node p1135 p1135) p1138)) (node (node p1136 p1136) p1137))) (node p1125 (node (node (node (node (node (node p1136 p1136) p1137) (node (node p1135 p1135) p1138)) (node (node p1136 p1136) p1137)) (node (node (node (node p1136 p1136) p1137) (node (node p1135 p1135) p1138)) (node (node p1136 p1136) p1137))) (node (node p1124 p1124) (node (node p1125 p1125) p1127)))) p1136]
      by_cases hm651 : c4 v1 p1126
      · obtain ⟨p1139, p1140, ea652, eb653⟩ := c4_elim hm651
        have e654 := (ea652).symm
        subst e654
        have e655 := (eb653).symm
        subst e655
        rw [op_c4 p1139 p1140 hm600 hm617 hm634]
        have hn656 := ref98 p1125 p1139 p1140 p1124 p1127
        have hn657 := ref99 p1125 p1139 p1140 p1124 p1127
        have hn658 := ref100 p1125 p1139 p1140 p1124 p1127
        have hn659 := ref101 p1125 p1139 p1140 p1124 p1127
        rw [op_free hn656 hn657 hn658 hn659]
        have hn660 := ref102 p1139 p1140 p1125 p1124 p1127
        have hn661 := ref103 p1139 p1140 p1125 p1124 p1127
        have hn662 := ref104 p1139 p1140 p1125 p1124 p1127
        have hn663 := ref105 p1139 p1140 p1125 p1124 p1127
        rw [op_free hn660 hn661 hn662 hn663]
        have hn664 := ref106 p1139 p1140 p1125 p1124 p1127
        have hn665 := ref107 p1139 p1140 p1125 p1124 p1127
        have hn666 := ref108 p1139 p1140 p1125 p1124 p1127
        have hn667 := ref109 p1139 p1140 p1125 p1124 p1127
        rw [op_free hn664 hn665 hn666 hn667]
        rw [op_c1 (node p1139 (node p1139 (node (node (node (node p1139 p1139) p1140) (node (node p1139 p1139) p1140)) (node (node p1139 p1139) p1140)))) (node p1125 (node (node (node p1139 (node (node (node (node p1139 p1139) p1140) (node (node p1139 p1139) p1140)) (node (node p1139 p1139) p1140))) (node p1139 (node (node (node (node p1139 p1139) p1140) (node (node p1139 p1139) p1140)) (node (node p1139 p1139) p1140)))) (node (node p1124 p1124) (node (node p1125 p1125) p1127)))) (node (node p1139 p1139) p1140)]
      rw [op_free hm600 hm617 hm634 hm651]
      have hn668 := ref110 p1125 p1126 p1124 p1127 v1
      have hn669 := ref111 p1125 p1126 p1124 p1127 v1
      have hn670 := ref112 p1125 p1126 p1124 p1127 v1
      have hn671 := ref113 p1125 p1126 p1124 p1127 v1
      rw [op_free hn668 hn669 hn670 hn671]
      have hn672 := ref114 v1 p1125 p1126 p1124 p1127
      have hn673 := ref115 v1 p1125 p1126 p1124 p1127
      have hn674 := ref116 v1 p1125 p1126 p1124 p1127
      have hn675 := ref117 v1 p1125 p1126 p1124 p1127
      rw [op_free hn672 hn673 hn674 hn675]
      have hn676 := ref118 v1 p1125 p1126 p1124 p1127
      have hn677 := ref119 v1 p1125 p1126 p1124 p1127
      have hn678 := ref120 v1 p1125 p1126 p1124 p1127
      have hn679 := ref121 v1 p1125 p1126 p1124 p1127
      rw [op_free hn676 hn677 hn678 hn679]
      rw [op_c1 v1 (node p1125 (node (node p1126 p1126) (node (node p1124 p1124) (node (node p1125 p1125) p1127)))) (node v1 p1126)]
    by_cases hm680 : c3 p1103 v0
    · obtain ⟨p1141, p1142, p1143, p1144, ea681, eb682⟩ := c3_elim hm680
      have e683 := (ea681).symm
      subst e683
      have e684 := (eb682).symm
      subst e684
      rw [op_c3 p1141 p1142 p1143 p1144 hm494 hm595]
      by_cases hm685 : c1 v1 p1142
      · obtain ⟨p1145, p1146, p1147, ea686, eb687⟩ := c1_elim hm685
        have e688 := (ea686).symm
        subst e688
        have e689 := eb687
        subst e689
        rw [op_c1 p1142 p1146 p1147]
        have hn690 := ref122 p1142 p1143 p1141 p1144 p1146
        have hn691 := ref123 p1142 p1143 p1141 p1144 p1146
        have hn692 := ref124 p1142 p1143 p1141 p1144 p1146
        have hn693 := ref125 p1142 p1143 p1141 p1144 p1146
        rw [op_free hn690 hn691 hn692 hn693]
        have hn694 := ref126 p1142 p1146 p1147 p1143 p1141 p1144
        have hn695 := ref127 p1142 p1146 p1147 p1143 p1141 p1144
        have hn696 := ref128 p1142 p1146 p1147 p1143 p1141 p1144
        have hn697 := ref129 p1142 p1146 p1147 p1143 p1141 p1144
        rw [op_free hn694 hn695 hn696 hn697]
        have hn698 := ref130 p1142 p1146 p1147 p1143 p1141 p1144
        have hn699 := ref131 p1142 p1146 p1147 p1143 p1141 p1144
        have hn700 := ref132 p1142 p1146 p1147 p1143 p1141 p1144
        have hn701 := ref133 p1142 p1146 p1147 p1143 p1141 p1144
        rw [op_free hn698 hn699 hn700 hn701]
        rw [op_c1 (node (node p1142 (node (node p1146 p1146) p1147)) p1142) (node (node (node (node p1142 p1142) p1143) (node (node p1141 p1141) p1144)) (node (node p1142 p1142) p1143)) p1146]
      by_cases hm702 : c2 v1 p1142
      · obtain ⟨p1148, p1149, p1150, p1151, ea703, eb704⟩ := c2_elim hm702
        have e705 := (ea703).symm
        subst e705
        have e706 := (eb704).symm
        subst e706
        rw [op_c2 p1148 p1149 p1150 p1151 hm685]
        have hn707 := ref134 p1149 p1150 p1148 p1151 p1143 p1141 p1144
        have hn708 := ref135 p1149 p1150 p1148 p1151 p1143 p1141 p1144
        have hn709 := ref136 p1149 p1150 p1148 p1151 p1143 p1141 p1144
        have hn710 := ref137 p1149 p1150 p1148 p1151 p1143 p1141 p1144
        rw [op_free hn707 hn708 hn709 hn710]
        have hn711 := ref138 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn712 := ref139 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn713 := ref140 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn714 := ref141 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        rw [op_free hn711 hn712 hn713 hn714]
        have hn715 := ref142 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn716 := ref143 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn717 := ref144 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        have hn718 := ref145 p1148 p1149 p1150 p1151 p1143 p1141 p1144
        rw [op_free hn715 hn716 hn717 hn718]
        rw [op_c1 (node p1148 (node p1149 (node (node p1150 p1150) (node (node p1148 p1148) (node (node p1149 p1149) p1151))))) (node (node (node (node (node p1149 (node (node p1150 p1150) (node (node p1148 p1148) (node (node p1149 p1149) p1151)))) (node p1149 (node (node p1150 p1150) (node (node p1148 p1148) (node (node p1149 p1149) p1151))))) p1143) (node (node p1141 p1141) p1144)) (node (node (node p1149 (node (node p1150 p1150) (node (node p1148 p1148) (node (node p1149 p1149) p1151)))) (node p1149 (node (node p1150 p1150) (node (node p1148 p1148) (node (node p1149 p1149) p1151))))) p1143)) p1150]
      by_cases hm719 : c3 v1 p1142
      · obtain ⟨p1152, p1153, p1154, p1155, ea720, eb721⟩ := c3_elim hm719
        have e722 := (ea720).symm
        subst e722
        have e723 := (eb721).symm
        subst e723
        rw [op_c3 p1152 p1153 p1154 p1155 hm685 hm702]
        have hn724 := ref146 p1153 p1154 p1152 p1155 p1143 p1141 p1144
        have hn725 := ref147 p1153 p1154 p1152 p1155 p1143 p1141 p1144
        have hn726 := ref148 p1153 p1154 p1152 p1155 p1143 p1141 p1144
        have hn727 := ref149 p1153 p1154 p1152 p1155 p1143 p1141 p1144
        rw [op_free hn724 hn725 hn726 hn727]
        have hn728 := ref150 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn729 := ref151 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn730 := ref152 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn731 := ref153 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        rw [op_free hn728 hn729 hn730 hn731]
        have hn732 := ref154 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn733 := ref155 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn734 := ref156 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        have hn735 := ref157 p1152 p1153 p1154 p1155 p1143 p1141 p1144
        rw [op_free hn732 hn733 hn734 hn735]
        rw [op_c1 (node p1152 (node (node (node (node p1153 p1153) p1154) (node (node p1152 p1152) p1155)) (node (node p1153 p1153) p1154))) (node (node (node (node (node (node (node (node p1153 p1153) p1154) (node (node p1152 p1152) p1155)) (node (node p1153 p1153) p1154)) (node (node (node (node p1153 p1153) p1154) (node (node p1152 p1152) p1155)) (node (node p1153 p1153) p1154))) p1143) (node (node p1141 p1141) p1144)) (node (node (node (node (node (node p1153 p1153) p1154) (node (node p1152 p1152) p1155)) (node (node p1153 p1153) p1154)) (node (node (node (node p1153 p1153) p1154) (node (node p1152 p1152) p1155)) (node (node p1153 p1153) p1154))) p1143)) p1153]
      by_cases hm736 : c4 v1 p1142
      · obtain ⟨p1156, p1157, ea737, eb738⟩ := c4_elim hm736
        have e739 := (ea737).symm
        subst e739
        have e740 := (eb738).symm
        subst e740
        rw [op_c4 p1156 p1157 hm685 hm702 hm719]
        have hn741 := ref158 p1156 p1157 p1143 p1141 p1144
        have hn742 := ref159 p1156 p1157 p1143 p1141 p1144
        have hn743 := ref160 p1156 p1157 p1143 p1141 p1144
        have hn744 := ref161 p1156 p1157 p1143 p1141 p1144
        rw [op_free hn741 hn742 hn743 hn744]
        have hn745 := ref162 p1156 p1157 p1143 p1141 p1144
        have hn746 := ref163 p1156 p1157 p1143 p1141 p1144
        have hn747 := ref164 p1156 p1157 p1143 p1141 p1144
        have hn748 := ref165 p1156 p1157 p1143 p1141 p1144
        rw [op_free hn745 hn746 hn747 hn748]
        have hn749 := ref166 p1156 p1157 p1143 p1141 p1144
        have hn750 := ref167 p1156 p1157 p1143 p1141 p1144
        have hn751 := ref168 p1156 p1157 p1143 p1141 p1144
        have hn752 := ref169 p1156 p1157 p1143 p1141 p1144
        rw [op_free hn749 hn750 hn751 hn752]
        rw [op_c1 (node p1156 (node p1156 (node (node (node (node p1156 p1156) p1157) (node (node p1156 p1156) p1157)) (node (node p1156 p1156) p1157)))) (node (node (node (node (node p1156 (node (node (node (node p1156 p1156) p1157) (node (node p1156 p1156) p1157)) (node (node p1156 p1156) p1157))) (node p1156 (node (node (node (node p1156 p1156) p1157) (node (node p1156 p1156) p1157)) (node (node p1156 p1156) p1157)))) p1143) (node (node p1141 p1141) p1144)) (node (node (node p1156 (node (node (node (node p1156 p1156) p1157) (node (node p1156 p1156) p1157)) (node (node p1156 p1156) p1157))) (node p1156 (node (node (node (node p1156 p1156) p1157) (node (node p1156 p1156) p1157)) (node (node p1156 p1156) p1157)))) p1143)) (node (node p1156 p1156) p1157)]
      rw [op_free hm685 hm702 hm719 hm736]
      have hn753 := ref170 p1142 p1143 p1141 p1144 v1
      have hn754 := ref171 p1142 p1143 p1141 p1144 v1
      have hn755 := ref172 p1142 p1143 p1141 p1144 v1
      have hn756 := ref173 p1142 p1143 p1141 p1144 v1
      rw [op_free hn753 hn754 hn755 hn756]
      have hn757 := ref174 v1 p1142 p1143 p1141 p1144
      have hn758 := ref175 v1 p1142 p1143 p1141 p1144
      have hn759 := ref176 v1 p1142 p1143 p1141 p1144
      have hn760 := ref177 v1 p1142 p1143 p1141 p1144
      rw [op_free hn757 hn758 hn759 hn760]
      have hn761 := ref178 v1 p1142 p1143 p1141 p1144
      have hn762 := ref179 v1 p1142 p1143 p1141 p1144
      have hn763 := ref180 v1 p1142 p1143 p1141 p1144
      have hn764 := ref181 v1 p1142 p1143 p1141 p1144
      rw [op_free hn761 hn762 hn763 hn764]
      rw [op_c1 v1 (node (node (node (node p1142 p1142) p1143) (node (node p1141 p1141) p1144)) (node (node p1142 p1142) p1143)) (node v1 p1142)]
    by_cases hm765 : c4 p1103 v0
    · obtain ⟨p1158, p1159, ea766, eb767⟩ := c4_elim hm765
      have e768 := (ea766).symm
      subst e768
      have e769 := (eb767).symm
      subst e769
      rw [op_c4 p1158 p1159 hm494 hm595 hm680]
      by_cases hm770 : c1 v1 (node (node p1158 p1158) p1159)
      · obtain ⟨p1160, p1161, p1162, ea771, eb772⟩ := c1_elim hm770
        have e773 := (ea771).symm
        subst e773
        have e774 := eb772
        subst e774
        rw [op_c1 (node (node p1158 p1158) p1159) p1161 p1162]
        have hn775 := ref182 p1158 p1159 p1161
        have hn776 := ref183 p1158 p1159 p1161
        have hn777 := ref184 p1158 p1159 p1161
        have hn778 := ref185 p1158 p1159 p1161
        rw [op_free hn775 hn776 hn777 hn778]
        have hn779 := ref186 p1158 p1159 p1161 p1162
        have hn780 := ref187 p1158 p1159 p1161 p1162
        have hn781 := ref188 p1158 p1159 p1161 p1162
        have hn782 := ref189 p1158 p1159 p1161 p1162
        rw [op_free hn779 hn780 hn781 hn782]
        have hn783 := ref190 p1158 p1159 p1161 p1162
        have hn784 := ref191 p1158 p1159 p1161 p1162
        have hn785 := ref192 p1158 p1159 p1161 p1162
        have hn786 := ref193 p1158 p1159 p1161 p1162
        rw [op_free hn783 hn784 hn785 hn786]
        rw [op_c1 (node (node (node (node p1158 p1158) p1159) (node (node p1161 p1161) p1162)) (node (node p1158 p1158) p1159)) (node p1158 (node (node (node (node p1158 p1158) p1159) (node (node p1158 p1158) p1159)) (node (node p1158 p1158) p1159))) p1161]
      by_cases hm787 : c2 v1 (node (node p1158 p1158) p1159)
      · obtain ⟨p1163, p1164, p1165, p1166, ea788, eb789⟩ := c2_elim hm787
        have e790 := (ea788).symm
        subst e790
        have e791 := Tr.node.inj eb789
        have e792 := e791.1
        subst e792
        have e793 := (e791.2).symm
        subst e793
        rw [op_c2 p1163 (node p1158 p1158) p1165 p1166 hm770]
        have hn794 := ref194 p1158 p1165 p1163 p1166
        have hn795 := ref195 p1158 p1165 p1163 p1166
        have hn796 := ref196 p1158 p1165 p1163 p1166
        have hn797 := ref197 p1158 p1165 p1163 p1166
        rw [op_free hn794 hn795 hn796 hn797]
        have hn798 := ref198 p1163 p1158 p1165 p1166
        have hn799 := ref199 p1163 p1158 p1165 p1166
        have hn800 := ref200 p1163 p1158 p1165 p1166
        have hn801 := ref201 p1163 p1158 p1165 p1166
        rw [op_free hn798 hn799 hn800 hn801]
        have hn802 := ref202 p1163 p1158 p1165 p1166
        have hn803 := ref203 p1163 p1158 p1165 p1166
        have hn804 := ref204 p1163 p1158 p1165 p1166
        have hn805 := ref205 p1163 p1158 p1165 p1166
        rw [op_free hn802 hn803 hn804 hn805]
        rw [op_c1 (node p1163 (node (node p1158 p1158) (node (node p1165 p1165) (node (node p1163 p1163) (node (node (node p1158 p1158) (node p1158 p1158)) p1166))))) (node p1158 (node (node (node (node p1158 p1158) (node (node p1165 p1165) (node (node p1163 p1163) (node (node (node p1158 p1158) (node p1158 p1158)) p1166)))) (node (node p1158 p1158) (node (node p1165 p1165) (node (node p1163 p1163) (node (node (node p1158 p1158) (node p1158 p1158)) p1166))))) (node (node p1158 p1158) (node (node p1165 p1165) (node (node p1163 p1163) (node (node (node p1158 p1158) (node p1158 p1158)) p1166)))))) p1165]
      by_cases hm806 : c3 v1 (node (node p1158 p1158) p1159)
      · obtain ⟨p1167, p1168, p1169, p1170, ea807, eb808⟩ := c3_elim hm806
        have e809 := (ea807).symm
        subst e809
        have e810 := Tr.node.inj eb808
        have e811 := Tr.node.inj e810.1
        have e812 := (e811.1).symm
        subst e812
        have e813 := Tr.node.inj e811.2
        have e814 := Tr.node.inj e813.1
        have e815 := (e814.1).symm
        subst e815
        have e816 := e813.2
        subst e816
        have e817 := (e810.2).symm
        subst e817
        rw [op_c3 p1167 p1167 p1169 p1169 hm770 hm787]
        have hn818 := ref206 p1167 p1169
        have hn819 := ref207 p1167 p1169
        have hn820 := ref208 p1167 p1169
        have hn821 := ref209 p1167 p1169
        rw [op_free hn818 hn819 hn820 hn821]
        have hn822 := ref210 p1167 p1169
        have hn823 := ref211 p1167 p1169
        have hn824 := ref212 p1167 p1169
        have hn825 := ref213 p1167 p1169
        rw [op_free hn822 hn823 hn824 hn825]
        have hn826 := ref214 p1167 p1169
        have hn827 := ref215 p1167 p1169
        have hn828 := ref216 p1167 p1169
        have hn829 := ref217 p1167 p1169
        rw [op_free hn826 hn827 hn828 hn829]
        rw [op_c1 (node p1167 (node (node (node (node p1167 p1167) p1169) (node (node p1167 p1167) p1169)) (node (node p1167 p1167) p1169))) (node (node (node p1167 p1167) p1169) (node (node (node (node (node (node p1167 p1167) p1169) (node (node p1167 p1167) p1169)) (node (node p1167 p1167) p1169)) (node (node (node (node p1167 p1167) p1169) (node (node p1167 p1167) p1169)) (node (node p1167 p1167) p1169))) (node (node (node (node p1167 p1167) p1169) (node (node p1167 p1167) p1169)) (node (node p1167 p1167) p1169)))) p1167]
      by_cases hm830 : c4 v1 (node (node p1158 p1158) p1159)
      · obtain ⟨p1171, p1172, ea831, eb832⟩ := c4_elim hm830
        have e833 := (ea831).symm
        subst e833
        have e834 := Tr.node.inj eb832
        have e835 := e834.1
        subst e835
        have e836 := (e834.2).symm
        subst e836
        rw [op_c4 (node p1158 p1158) p1172 hm770 hm787 hm806]
        have hn837 := ref218 p1158 p1172
        have hn838 := ref219 p1158 p1172
        have hn839 := ref220 p1158 p1172
        have hn840 := ref221 p1158 p1172
        rw [op_free hn837 hn838 hn839 hn840]
        have hn841 := ref222 p1158 p1172
        have hn842 := ref223 p1158 p1172
        have hn843 := ref224 p1158 p1172
        have hn844 := ref225 p1158 p1172
        rw [op_free hn841 hn842 hn843 hn844]
        have hn845 := ref226 p1158 p1172
        have hn846 := ref227 p1158 p1172
        have hn847 := ref228 p1158 p1172
        have hn848 := ref229 p1158 p1172
        rw [op_free hn845 hn846 hn847 hn848]
        rw [op_c1 (node (node p1158 p1158) (node (node p1158 p1158) (node (node (node (node (node p1158 p1158) (node p1158 p1158)) p1172) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)))) (node p1158 (node (node (node (node p1158 p1158) (node (node (node (node (node p1158 p1158) (node p1158 p1158)) p1172) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)) (node (node (node p1158 p1158) (node p1158 p1158)) p1172))) (node (node p1158 p1158) (node (node (node (node (node p1158 p1158) (node p1158 p1158)) p1172) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)))) (node (node p1158 p1158) (node (node (node (node (node p1158 p1158) (node p1158 p1158)) p1172) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)) (node (node (node p1158 p1158) (node p1158 p1158)) p1172))))) (node (node (node p1158 p1158) (node p1158 p1158)) p1172)]
      rw [op_free hm770 hm787 hm806 hm830]
      have hn849 := ref230 p1158 p1159 v1
      have hn850 := ref231 p1158 p1159 v1
      have hn851 := ref232 p1158 p1159 v1
      have hn852 := ref233 p1158 p1159 v1
      rw [op_free hn849 hn850 hn851 hn852]
      have hn853 := ref234 v1 p1158 p1159
      have hn854 := ref235 v1 p1158 p1159
      have hn855 := ref236 v1 p1158 p1159
      have hn856 := ref237 v1 p1158 p1159
      rw [op_free hn853 hn854 hn855 hn856]
      have hn857 := ref238 v1 p1158 p1159
      have hn858 := ref239 v1 p1158 p1159
      have hn859 := ref240 v1 p1158 p1159
      have hn860 := ref241 v1 p1158 p1159
      rw [op_free hn857 hn858 hn859 hn860]
      rw [op_c1 v1 (node p1158 (node (node (node (node p1158 p1158) p1159) (node (node p1158 p1158) p1159)) (node (node p1158 p1158) p1159))) (node v1 (node (node p1158 p1158) p1159))]
    rw [op_free hm494 hm595 hm680 hm765]
    by_cases hm861 : c1 v1 (node p1103 v0)
    · obtain ⟨p1173, p1174, p1175, ea862, eb863⟩ := c1_elim hm861
      have e864 := (ea862).symm
      subst e864
      have e865 := eb863
      subst e865
      rw [op_c1 (node p1103 v0) p1174 p1175]
      have hn866 := ref5 v0 p1174
      have hn867 := ref6 v0 p1174
      have hn868 := ref7 v0 p1174
      have hn869 := ref8 v0 p1174
      rw [op_free hn866 hn867 hn868 hn869]
      by_cases hm870 : c1 (node (node (node p1103 v0) (node (node p1174 p1174) p1175)) (node p1103 v0)) (node (node v0 v0) p1174)
      · obtain ⟨p1176, p1177, p1178, ea871, eb872⟩ := c1_elim hm870
        have e873 := Tr.node.inj ea871
        have e874 := Tr.node.inj e873.1
        have e875 := e874.1
        subst e875
        have e876 := Tr.node.inj e874.2
        have e877 := Tr.node.inj e876.1
        have e878 := e877.1
        subst e878
        have e879 := e876.2
        subst e879
        have e880 := Tr.node.inj eb872
        have e881 := e880.1
        subst e881
        have e882 := (e880.2).symm
        subst e882
        rw [op_c1 (node (node v0 v0) v0) v0 p1175]
        have hn883 := ref242 v0 p1175
        have hn884 := ref243 v0 p1175
        have hn885 := ref244 v0 p1175
        have hn886 := ref245 v0 p1175
        rw [op_free hn883 hn884 hn885 hn886]
        have hn887 := ref246 v0 p1175
        have hn888 := ref247 v0 p1175
        rw [op_c3 v0 v0 v0 p1175 hn887 hn888]
      have hn889 := ref248 p1103 v0 p1174 p1175
      have hn890 := ref249 p1103 v0 p1174 p1175
      have hn891 := ref250 p1103 v0 p1174 p1175
      rw [op_free hm870 hn889 hn890 hn891]
      have hn892 := ref251 p1103 v0 p1174 p1175
      have hn893 := ref252 p1103 v0 p1174 p1175
      have hn894 := ref253 p1103 v0 p1174 p1175
      have hn895 := ref254 p1103 v0 p1174 p1175
      rw [op_free hn892 hn893 hn894 hn895]
      rw [op_c1 (node (node (node p1103 v0) (node (node p1174 p1174) p1175)) (node p1103 v0)) v0 p1174]
    by_cases hm896 : c2 v1 (node p1103 v0)
    · obtain ⟨p1179, p1180, p1181, p1182, ea897, eb898⟩ := c2_elim hm896
      have e899 := (ea897).symm
      subst e899
      have e900 := Tr.node.inj eb898
      have e901 := e900.1
      subst e901
      have e902 := (e900.2).symm
      subst e902
      rw [op_c2 p1179 p1103 p1181 p1182 hm861]
      have hn903 := ref255 p1181 p1179 p1103 p1182
      have hn904 := ref256 p1181 p1179 p1103 p1182
      have hn905 := ref257 p1181 p1179 p1103 p1182
      have hn906 := ref258 p1181 p1179 p1103 p1182
      rw [op_free hn903 hn904 hn905 hn906]
      have hn907 := ref259 p1179 p1103 p1181 p1182
      have hn908 := ref260 p1179 p1103 p1181 p1182
      have hn909 := ref261 p1179 p1103 p1181 p1182
      have hn910 := ref262 p1179 p1103 p1181 p1182
      rw [op_free hn907 hn908 hn909 hn910]
      have hn911 := ref263 p1179 p1103 p1181 p1182
      have hn912 := ref264 p1179 p1103 p1181 p1182
      have hn913 := ref265 p1179 p1103 p1181 p1182
      have hn914 := ref266 p1179 p1103 p1181 p1182
      rw [op_free hn911 hn912 hn913 hn914]
      rw [op_c1 (node p1179 (node p1103 (node (node p1181 p1181) (node (node p1179 p1179) (node (node p1103 p1103) p1182))))) (node (node p1181 p1181) (node (node p1179 p1179) (node (node p1103 p1103) p1182))) p1181]
    by_cases hm915 : c3 v1 (node p1103 v0)
    · obtain ⟨p1183, p1184, p1185, p1186, ea916, eb917⟩ := c3_elim hm915
      have e918 := (ea916).symm
      subst e918
      have e919 := Tr.node.inj eb917
      have e920 := (e919.1).symm
      subst e920
      have e921 := (e919.2).symm
      subst e921
      rw [op_c3 p1183 p1184 p1185 p1186 hm861 hm896]
      have hn922 := ref267 p1184 p1185
      have hn923 := ref268 p1184 p1185
      have hn924 := ref269 p1184 p1185
      have hn925 := ref270 p1184 p1185
      rw [op_free hn922 hn923 hn924 hn925]
      have hn926 := ref271 p1183 p1184 p1185 p1186
      have hn927 := ref272 p1183 p1184 p1185 p1186
      have hn928 := ref273 p1183 p1184 p1185 p1186
      have hn929 := ref274 p1183 p1184 p1185 p1186
      rw [op_free hn926 hn927 hn928 hn929]
      have hn930 := ref275 p1183 p1184 p1185 p1186
      have hn931 := ref276 p1183 p1184 p1185 p1186
      have hn932 := ref277 p1183 p1184 p1185 p1186
      have hn933 := ref278 p1183 p1184 p1185 p1186
      rw [op_free hn930 hn931 hn932 hn933]
      rw [op_c1 (node p1183 (node (node (node (node p1184 p1184) p1185) (node (node p1183 p1183) p1186)) (node (node p1184 p1184) p1185))) (node (node p1184 p1184) p1185) p1184]
    by_cases hm934 : c4 v1 (node p1103 v0)
    · obtain ⟨p1187, p1188, ea935, eb936⟩ := c4_elim hm934
      have e937 := (ea935).symm
      subst e937
      have e938 := Tr.node.inj eb936
      have e939 := e938.1
      subst e939
      have e940 := (e938.2).symm
      subst e940
      rw [op_c4 p1103 p1188 hm861 hm896 hm915]
      have hn941 := ref279 p1103 p1188
      have hn942 := ref280 p1103 p1188
      have hn943 := ref281 p1103 p1188
      have hn944 := ref282 p1103 p1188
      rw [op_free hn941 hn942 hn943 hn944]
      have hn945 := ref283 p1103 p1188
      have hn946 := ref284 p1103 p1188
      have hn947 := ref285 p1103 p1188
      have hn948 := ref286 p1103 p1188
      rw [op_free hn945 hn946 hn947 hn948]
      have hn949 := ref287 p1103 p1188
      have hn950 := ref288 p1103 p1188
      have hn951 := ref289 p1103 p1188
      have hn952 := ref290 p1103 p1188
      rw [op_free hn949 hn950 hn951 hn952]
      rw [op_c1 (node p1103 (node p1103 (node (node (node (node p1103 p1103) p1188) (node (node p1103 p1103) p1188)) (node (node p1103 p1103) p1188)))) (node (node (node (node p1103 p1103) p1188) (node (node p1103 p1103) p1188)) (node (node p1103 p1103) p1188)) (node (node p1103 p1103) p1188)]
    rw [op_free hm861 hm896 hm915 hm934]
    have hn953 := ref291 v0 v1 p1103
    have hn954 := ref292 v0 v1 p1103
    have hn955 := ref293 v0 v1 p1103
    have hn956 := ref294 v0 v1 p1103
    rw [op_free hn953 hn954 hn955 hn956]
    have hn957 := ref295 v1 v0 p1103
    have hn958 := ref296 v1 v0 p1103
    have hn959 := ref297 v1 v0 p1103
    have hn960 := ref298 v1 v0 p1103
    rw [op_free hn957 hn958 hn959 hn960]
    have hn961 := ref299 v1 v0 p1103
    have hn962 := ref300 v1 v0 p1103
    have hn963 := ref301 v1 v0 p1103
    have hn964 := ref302 v1 v0 p1103
    rw [op_free hn961 hn962 hn963 hn964]
    rw [op_c1 v1 v0 (node v1 (node p1103 v0))]
  by_cases hm965 : c3 v3 v2
  · obtain ⟨p1189, p1190, p1191, p1192, ea966, eb967⟩ := c3_elim hm965
    have e968 := (ea966).symm
    subst e968
    have e969 := (eb967).symm
    subst e969
    rw [op_c3 p1189 p1190 p1191 p1192 hm13 hm489]
    by_cases hm970 : c1 p1190 v0
    · obtain ⟨p1193, p1194, p1195, ea971, eb972⟩ := c1_elim hm970
      have e973 := (ea971).symm
      subst e973
      have e974 := eb972
      subst e974
      rw [op_c1 v0 p1194 p1195]
      by_cases hm975 : c1 v1 p1194
      · obtain ⟨p1196, p1197, p1198, ea976, eb977⟩ := c1_elim hm975
        have e978 := (ea976).symm
        subst e978
        have e979 := eb977
        subst e979
        rw [op_c1 p1194 p1197 p1198]
        have hn980 := ref5 v0 p1197
        have hn981 := ref6 v0 p1197
        have hn982 := ref7 v0 p1197
        have hn983 := ref8 v0 p1197
        rw [op_free hn980 hn981 hn982 hn983]
        by_cases hm984 : c1 (node (node p1194 (node (node p1197 p1197) p1198)) p1194) (node (node v0 v0) p1197)
        · obtain ⟨p1199, p1200, p1201, ea985, eb986⟩ := c1_elim hm984
          have e987 := Tr.node.inj ea985
          have e988 := Tr.node.inj e987.1
          have e989 := e988.1
          subst e989
          have e990 := Tr.node.inj e988.2
          have e991 := Tr.node.inj e990.1
          have e992 := e991.1
          subst e992
          have e993 := e990.2
          subst e993
          have e994 := eb986
          subst e994
          rw [op_c1 (node (node v0 v0) p1197) p1197 p1198]
          have hn995 := ref9 p1197 v0 p1198
          have hn996 := ref10 p1197 v0 p1198
          have hn997 := ref11 p1197 v0 p1198
          have hn998 := ref12 p1197 v0 p1198
          rw [op_free hn995 hn996 hn997 hn998]
          have hn999 := ref13 p1197 v0 p1198
          have hn1000 := ref14 p1197 v0 p1198
          rw [op_c3 p1197 v0 p1197 p1198 hn999 hn1000]
        have hn1001 := ref15 p1194 p1197 p1198 v0
        have hn1002 := ref16 p1194 p1197 p1198 v0
        have hn1003 := ref17 p1194 p1197 p1198 v0
        rw [op_free hm984 hn1001 hn1002 hn1003]
        have hn1004 := ref18 p1194 p1197 p1198 v0
        have hn1005 := ref19 p1194 p1197 p1198 v0
        have hn1006 := ref20 p1194 p1197 p1198 v0
        have hn1007 := ref21 p1194 p1197 p1198 v0
        rw [op_free hn1004 hn1005 hn1006 hn1007]
        rw [op_c1 (node (node p1194 (node (node p1197 p1197) p1198)) p1194) v0 p1197]
      by_cases hm1008 : c2 v1 p1194
      · obtain ⟨p1202, p1203, p1204, p1205, ea1009, eb1010⟩ := c2_elim hm1008
        have e1011 := (ea1009).symm
        subst e1011
        have e1012 := (eb1010).symm
        subst e1012
        rw [op_c2 p1202 p1203 p1204 p1205 hm975]
        have hn1013 := ref5 v0 p1204
        have hn1014 := ref6 v0 p1204
        have hn1015 := ref7 v0 p1204
        have hn1016 := ref8 v0 p1204
        rw [op_free hn1013 hn1014 hn1015 hn1016]
        have hn1017 := ref22 p1202 p1203 p1204 p1205 v0
        have hn1018 := ref23 p1202 p1203 p1204 p1205 v0
        have hn1019 := ref24 p1202 p1203 p1204 p1205 v0
        have hn1020 := ref25 p1202 p1203 p1204 p1205 v0
        rw [op_free hn1017 hn1018 hn1019 hn1020]
        have hn1021 := ref26 p1202 p1203 p1204 p1205 v0
        have hn1022 := ref27 p1202 p1203 p1204 p1205 v0
        have hn1023 := ref28 p1202 p1203 p1204 p1205 v0
        have hn1024 := ref29 p1202 p1203 p1204 p1205 v0
        rw [op_free hn1021 hn1022 hn1023 hn1024]
        rw [op_c1 (node p1202 (node p1203 (node (node p1204 p1204) (node (node p1202 p1202) (node (node p1203 p1203) p1205))))) v0 p1204]
      by_cases hm1025 : c3 v1 p1194
      · obtain ⟨p1206, p1207, p1208, p1209, ea1026, eb1027⟩ := c3_elim hm1025
        have e1028 := (ea1026).symm
        subst e1028
        have e1029 := (eb1027).symm
        subst e1029
        rw [op_c3 p1206 p1207 p1208 p1209 hm975 hm1008]
        have hn1030 := ref5 v0 p1207
        have hn1031 := ref6 v0 p1207
        have hn1032 := ref7 v0 p1207
        have hn1033 := ref8 v0 p1207
        rw [op_free hn1030 hn1031 hn1032 hn1033]
        have hn1034 := ref30 p1206 p1207 p1208 p1209 v0
        have hn1035 := ref31 p1206 p1207 p1208 p1209 v0
        have hn1036 := ref32 p1206 p1207 p1208 p1209 v0
        have hn1037 := ref33 p1206 p1207 p1208 p1209 v0
        rw [op_free hn1034 hn1035 hn1036 hn1037]
        have hn1038 := ref34 p1206 p1207 p1208 p1209 v0
        have hn1039 := ref35 p1206 p1207 p1208 p1209 v0
        have hn1040 := ref36 p1206 p1207 p1208 p1209 v0
        have hn1041 := ref37 p1206 p1207 p1208 p1209 v0
        rw [op_free hn1038 hn1039 hn1040 hn1041]
        rw [op_c1 (node p1206 (node (node (node (node p1207 p1207) p1208) (node (node p1206 p1206) p1209)) (node (node p1207 p1207) p1208))) v0 p1207]
      by_cases hm1042 : c4 v1 p1194
      · obtain ⟨p1210, p1211, ea1043, eb1044⟩ := c4_elim hm1042
        have e1045 := (ea1043).symm
        subst e1045
        have e1046 := (eb1044).symm
        subst e1046
        rw [op_c4 p1210 p1211 hm975 hm1008 hm1025]
        have hn1047 := ref38 v0 p1210 p1211
        have hn1048 := ref39 v0 p1210 p1211
        have hn1049 := ref40 v0 p1210 p1211
        have hn1050 := ref41 v0 p1210 p1211
        rw [op_free hn1047 hn1048 hn1049 hn1050]
        have hn1051 := ref42 p1210 p1211 v0
        have hn1052 := ref43 p1210 p1211 v0
        have hn1053 := ref44 p1210 p1211 v0
        have hn1054 := ref45 p1210 p1211 v0
        rw [op_free hn1051 hn1052 hn1053 hn1054]
        have hn1055 := ref46 p1210 p1211 v0
        have hn1056 := ref47 p1210 p1211 v0
        have hn1057 := ref48 p1210 p1211 v0
        have hn1058 := ref49 p1210 p1211 v0
        rw [op_free hn1055 hn1056 hn1057 hn1058]
        rw [op_c1 (node p1210 (node p1210 (node (node (node (node p1210 p1210) p1211) (node (node p1210 p1210) p1211)) (node (node p1210 p1210) p1211)))) v0 (node (node p1210 p1210) p1211)]
      rw [op_free hm975 hm1008 hm1025 hm1042]
      have hn1059 := ref50 v0 v1 p1194
      have hn1060 := ref51 v0 v1 p1194
      have hn1061 := ref52 v0 v1 p1194
      have hn1062 := ref53 v0 v1 p1194
      rw [op_free hn1059 hn1060 hn1061 hn1062]
      have hn1063 := ref54 v1 v0 p1194
      have hn1064 := ref55 v1 v0 p1194
      have hn1065 := ref56 v1 v0 p1194
      have hn1066 := ref57 v1 v0 p1194
      rw [op_free hn1063 hn1064 hn1065 hn1066]
      have hn1067 := ref58 v1 v0 p1194
      have hn1068 := ref59 v1 v0 p1194
      have hn1069 := ref60 v1 v0 p1194
      have hn1070 := ref61 v1 v0 p1194
      rw [op_free hn1067 hn1068 hn1069 hn1070]
      rw [op_c1 v1 v0 (node v1 p1194)]
    by_cases hm1071 : c2 p1190 v0
    · obtain ⟨p1212, p1213, p1214, p1215, ea1072, eb1073⟩ := c2_elim hm1071
      have e1074 := (ea1072).symm
      subst e1074
      have e1075 := (eb1073).symm
      subst e1075
      rw [op_c2 p1212 p1213 p1214 p1215 hm970]
      by_cases hm1076 : c1 v1 p1214
      · obtain ⟨p1216, p1217, p1218, ea1077, eb1078⟩ := c1_elim hm1076
        have e1079 := (ea1077).symm
        subst e1079
        have e1080 := eb1078
        subst e1080
        rw [op_c1 p1214 p1217 p1218]
        have hn1081 := ref62 p1213 p1214 p1212 p1215 p1217
        have hn1082 := ref63 p1213 p1214 p1212 p1215 p1217
        have hn1083 := ref64 p1213 p1214 p1212 p1215 p1217
        have hn1084 := ref65 p1213 p1214 p1212 p1215 p1217
        rw [op_free hn1081 hn1082 hn1083 hn1084]
        have hn1085 := ref66 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1086 := ref67 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1087 := ref68 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1088 := ref69 p1214 p1217 p1218 p1213 p1212 p1215
        rw [op_free hn1085 hn1086 hn1087 hn1088]
        have hn1089 := ref70 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1090 := ref71 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1091 := ref72 p1214 p1217 p1218 p1213 p1212 p1215
        have hn1092 := ref73 p1214 p1217 p1218 p1213 p1212 p1215
        rw [op_free hn1089 hn1090 hn1091 hn1092]
        rw [op_c1 (node (node p1214 (node (node p1217 p1217) p1218)) p1214) (node p1213 (node (node p1214 p1214) (node (node p1212 p1212) (node (node p1213 p1213) p1215)))) p1217]
      by_cases hm1093 : c2 v1 p1214
      · obtain ⟨p1219, p1220, p1221, p1222, ea1094, eb1095⟩ := c2_elim hm1093
        have e1096 := (ea1094).symm
        subst e1096
        have e1097 := (eb1095).symm
        subst e1097
        rw [op_c2 p1219 p1220 p1221 p1222 hm1076]
        have hn1098 := ref74 p1213 p1220 p1221 p1219 p1222 p1212 p1215
        have hn1099 := ref75 p1213 p1220 p1221 p1219 p1222 p1212 p1215
        have hn1100 := ref76 p1213 p1220 p1221 p1219 p1222 p1212 p1215
        have hn1101 := ref77 p1213 p1220 p1221 p1219 p1222 p1212 p1215
        rw [op_free hn1098 hn1099 hn1100 hn1101]
        have hn1102 := ref78 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1103 := ref79 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1104 := ref80 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1105 := ref81 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        rw [op_free hn1102 hn1103 hn1104 hn1105]
        have hn1106 := ref82 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1107 := ref83 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1108 := ref84 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        have hn1109 := ref85 p1219 p1220 p1221 p1222 p1213 p1212 p1215
        rw [op_free hn1106 hn1107 hn1108 hn1109]
        rw [op_c1 (node p1219 (node p1220 (node (node p1221 p1221) (node (node p1219 p1219) (node (node p1220 p1220) p1222))))) (node p1213 (node (node (node p1220 (node (node p1221 p1221) (node (node p1219 p1219) (node (node p1220 p1220) p1222)))) (node p1220 (node (node p1221 p1221) (node (node p1219 p1219) (node (node p1220 p1220) p1222))))) (node (node p1212 p1212) (node (node p1213 p1213) p1215)))) p1221]
      by_cases hm1110 : c3 v1 p1214
      · obtain ⟨p1223, p1224, p1225, p1226, ea1111, eb1112⟩ := c3_elim hm1110
        have e1113 := (ea1111).symm
        subst e1113
        have e1114 := (eb1112).symm
        subst e1114
        rw [op_c3 p1223 p1224 p1225 p1226 hm1076 hm1093]
        have hn1115 := ref86 p1213 p1224 p1225 p1223 p1226 p1212 p1215
        have hn1116 := ref87 p1213 p1224 p1225 p1223 p1226 p1212 p1215
        have hn1117 := ref88 p1213 p1224 p1225 p1223 p1226 p1212 p1215
        have hn1118 := ref89 p1213 p1224 p1225 p1223 p1226 p1212 p1215
        rw [op_free hn1115 hn1116 hn1117 hn1118]
        have hn1119 := ref90 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1120 := ref91 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1121 := ref92 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1122 := ref93 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        rw [op_free hn1119 hn1120 hn1121 hn1122]
        have hn1123 := ref94 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1124 := ref95 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1125 := ref96 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        have hn1126 := ref97 p1223 p1224 p1225 p1226 p1213 p1212 p1215
        rw [op_free hn1123 hn1124 hn1125 hn1126]
        rw [op_c1 (node p1223 (node (node (node (node p1224 p1224) p1225) (node (node p1223 p1223) p1226)) (node (node p1224 p1224) p1225))) (node p1213 (node (node (node (node (node (node p1224 p1224) p1225) (node (node p1223 p1223) p1226)) (node (node p1224 p1224) p1225)) (node (node (node (node p1224 p1224) p1225) (node (node p1223 p1223) p1226)) (node (node p1224 p1224) p1225))) (node (node p1212 p1212) (node (node p1213 p1213) p1215)))) p1224]
      by_cases hm1127 : c4 v1 p1214
      · obtain ⟨p1227, p1228, ea1128, eb1129⟩ := c4_elim hm1127
        have e1130 := (ea1128).symm
        subst e1130
        have e1131 := (eb1129).symm
        subst e1131
        rw [op_c4 p1227 p1228 hm1076 hm1093 hm1110]
        have hn1132 := ref98 p1213 p1227 p1228 p1212 p1215
        have hn1133 := ref99 p1213 p1227 p1228 p1212 p1215
        have hn1134 := ref100 p1213 p1227 p1228 p1212 p1215
        have hn1135 := ref101 p1213 p1227 p1228 p1212 p1215
        rw [op_free hn1132 hn1133 hn1134 hn1135]
        have hn1136 := ref102 p1227 p1228 p1213 p1212 p1215
        have hn1137 := ref103 p1227 p1228 p1213 p1212 p1215
        have hn1138 := ref104 p1227 p1228 p1213 p1212 p1215
        have hn1139 := ref105 p1227 p1228 p1213 p1212 p1215
        rw [op_free hn1136 hn1137 hn1138 hn1139]
        have hn1140 := ref106 p1227 p1228 p1213 p1212 p1215
        have hn1141 := ref107 p1227 p1228 p1213 p1212 p1215
        have hn1142 := ref108 p1227 p1228 p1213 p1212 p1215
        have hn1143 := ref109 p1227 p1228 p1213 p1212 p1215
        rw [op_free hn1140 hn1141 hn1142 hn1143]
        rw [op_c1 (node p1227 (node p1227 (node (node (node (node p1227 p1227) p1228) (node (node p1227 p1227) p1228)) (node (node p1227 p1227) p1228)))) (node p1213 (node (node (node p1227 (node (node (node (node p1227 p1227) p1228) (node (node p1227 p1227) p1228)) (node (node p1227 p1227) p1228))) (node p1227 (node (node (node (node p1227 p1227) p1228) (node (node p1227 p1227) p1228)) (node (node p1227 p1227) p1228)))) (node (node p1212 p1212) (node (node p1213 p1213) p1215)))) (node (node p1227 p1227) p1228)]
      rw [op_free hm1076 hm1093 hm1110 hm1127]
      have hn1144 := ref110 p1213 p1214 p1212 p1215 v1
      have hn1145 := ref111 p1213 p1214 p1212 p1215 v1
      have hn1146 := ref112 p1213 p1214 p1212 p1215 v1
      have hn1147 := ref113 p1213 p1214 p1212 p1215 v1
      rw [op_free hn1144 hn1145 hn1146 hn1147]
      have hn1148 := ref114 v1 p1213 p1214 p1212 p1215
      have hn1149 := ref115 v1 p1213 p1214 p1212 p1215
      have hn1150 := ref116 v1 p1213 p1214 p1212 p1215
      have hn1151 := ref117 v1 p1213 p1214 p1212 p1215
      rw [op_free hn1148 hn1149 hn1150 hn1151]
      have hn1152 := ref118 v1 p1213 p1214 p1212 p1215
      have hn1153 := ref119 v1 p1213 p1214 p1212 p1215
      have hn1154 := ref120 v1 p1213 p1214 p1212 p1215
      have hn1155 := ref121 v1 p1213 p1214 p1212 p1215
      rw [op_free hn1152 hn1153 hn1154 hn1155]
      rw [op_c1 v1 (node p1213 (node (node p1214 p1214) (node (node p1212 p1212) (node (node p1213 p1213) p1215)))) (node v1 p1214)]
    by_cases hm1156 : c3 p1190 v0
    · obtain ⟨p1229, p1230, p1231, p1232, ea1157, eb1158⟩ := c3_elim hm1156
      have e1159 := (ea1157).symm
      subst e1159
      have e1160 := (eb1158).symm
      subst e1160
      rw [op_c3 p1229 p1230 p1231 p1232 hm970 hm1071]
      by_cases hm1161 : c1 v1 p1230
      · obtain ⟨p1233, p1234, p1235, ea1162, eb1163⟩ := c1_elim hm1161
        have e1164 := (ea1162).symm
        subst e1164
        have e1165 := eb1163
        subst e1165
        rw [op_c1 p1230 p1234 p1235]
        have hn1166 := ref122 p1230 p1231 p1229 p1232 p1234
        have hn1167 := ref123 p1230 p1231 p1229 p1232 p1234
        have hn1168 := ref124 p1230 p1231 p1229 p1232 p1234
        have hn1169 := ref125 p1230 p1231 p1229 p1232 p1234
        rw [op_free hn1166 hn1167 hn1168 hn1169]
        have hn1170 := ref126 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1171 := ref127 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1172 := ref128 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1173 := ref129 p1230 p1234 p1235 p1231 p1229 p1232
        rw [op_free hn1170 hn1171 hn1172 hn1173]
        have hn1174 := ref130 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1175 := ref131 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1176 := ref132 p1230 p1234 p1235 p1231 p1229 p1232
        have hn1177 := ref133 p1230 p1234 p1235 p1231 p1229 p1232
        rw [op_free hn1174 hn1175 hn1176 hn1177]
        rw [op_c1 (node (node p1230 (node (node p1234 p1234) p1235)) p1230) (node (node (node (node p1230 p1230) p1231) (node (node p1229 p1229) p1232)) (node (node p1230 p1230) p1231)) p1234]
      by_cases hm1178 : c2 v1 p1230
      · obtain ⟨p1236, p1237, p1238, p1239, ea1179, eb1180⟩ := c2_elim hm1178
        have e1181 := (ea1179).symm
        subst e1181
        have e1182 := (eb1180).symm
        subst e1182
        rw [op_c2 p1236 p1237 p1238 p1239 hm1161]
        have hn1183 := ref134 p1237 p1238 p1236 p1239 p1231 p1229 p1232
        have hn1184 := ref135 p1237 p1238 p1236 p1239 p1231 p1229 p1232
        have hn1185 := ref136 p1237 p1238 p1236 p1239 p1231 p1229 p1232
        have hn1186 := ref137 p1237 p1238 p1236 p1239 p1231 p1229 p1232
        rw [op_free hn1183 hn1184 hn1185 hn1186]
        have hn1187 := ref138 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1188 := ref139 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1189 := ref140 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1190 := ref141 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        rw [op_free hn1187 hn1188 hn1189 hn1190]
        have hn1191 := ref142 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1192 := ref143 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1193 := ref144 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        have hn1194 := ref145 p1236 p1237 p1238 p1239 p1231 p1229 p1232
        rw [op_free hn1191 hn1192 hn1193 hn1194]
        rw [op_c1 (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node (node (node (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) p1231) (node (node p1229 p1229) p1232)) (node (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) p1231)) p1238]
      by_cases hm1195 : c3 v1 p1230
      · obtain ⟨p1240, p1241, p1242, p1243, ea1196, eb1197⟩ := c3_elim hm1195
        have e1198 := (ea1196).symm
        subst e1198
        have e1199 := (eb1197).symm
        subst e1199
        rw [op_c3 p1240 p1241 p1242 p1243 hm1161 hm1178]
        have hn1200 := ref146 p1241 p1242 p1240 p1243 p1231 p1229 p1232
        have hn1201 := ref147 p1241 p1242 p1240 p1243 p1231 p1229 p1232
        have hn1202 := ref148 p1241 p1242 p1240 p1243 p1231 p1229 p1232
        have hn1203 := ref149 p1241 p1242 p1240 p1243 p1231 p1229 p1232
        rw [op_free hn1200 hn1201 hn1202 hn1203]
        have hn1204 := ref150 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1205 := ref151 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1206 := ref152 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1207 := ref153 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        rw [op_free hn1204 hn1205 hn1206 hn1207]
        have hn1208 := ref154 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1209 := ref155 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1210 := ref156 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        have hn1211 := ref157 p1240 p1241 p1242 p1243 p1231 p1229 p1232
        rw [op_free hn1208 hn1209 hn1210 hn1211]
        rw [op_c1 (node p1240 (node (node (node (node p1241 p1241) p1242) (node (node p1240 p1240) p1243)) (node (node p1241 p1241) p1242))) (node (node (node (node (node (node (node (node p1241 p1241) p1242) (node (node p1240 p1240) p1243)) (node (node p1241 p1241) p1242)) (node (node (node (node p1241 p1241) p1242) (node (node p1240 p1240) p1243)) (node (node p1241 p1241) p1242))) p1231) (node (node p1229 p1229) p1232)) (node (node (node (node (node (node p1241 p1241) p1242) (node (node p1240 p1240) p1243)) (node (node p1241 p1241) p1242)) (node (node (node (node p1241 p1241) p1242) (node (node p1240 p1240) p1243)) (node (node p1241 p1241) p1242))) p1231)) p1241]
      by_cases hm1212 : c4 v1 p1230
      · obtain ⟨p1244, p1245, ea1213, eb1214⟩ := c4_elim hm1212
        have e1215 := (ea1213).symm
        subst e1215
        have e1216 := (eb1214).symm
        subst e1216
        rw [op_c4 p1244 p1245 hm1161 hm1178 hm1195]
        have hn1217 := ref158 p1244 p1245 p1231 p1229 p1232
        have hn1218 := ref159 p1244 p1245 p1231 p1229 p1232
        have hn1219 := ref160 p1244 p1245 p1231 p1229 p1232
        have hn1220 := ref161 p1244 p1245 p1231 p1229 p1232
        rw [op_free hn1217 hn1218 hn1219 hn1220]
        have hn1221 := ref162 p1244 p1245 p1231 p1229 p1232
        have hn1222 := ref163 p1244 p1245 p1231 p1229 p1232
        have hn1223 := ref164 p1244 p1245 p1231 p1229 p1232
        have hn1224 := ref165 p1244 p1245 p1231 p1229 p1232
        rw [op_free hn1221 hn1222 hn1223 hn1224]
        have hn1225 := ref166 p1244 p1245 p1231 p1229 p1232
        have hn1226 := ref167 p1244 p1245 p1231 p1229 p1232
        have hn1227 := ref168 p1244 p1245 p1231 p1229 p1232
        have hn1228 := ref169 p1244 p1245 p1231 p1229 p1232
        rw [op_free hn1225 hn1226 hn1227 hn1228]
        rw [op_c1 (node p1244 (node p1244 (node (node (node (node p1244 p1244) p1245) (node (node p1244 p1244) p1245)) (node (node p1244 p1244) p1245)))) (node (node (node (node (node p1244 (node (node (node (node p1244 p1244) p1245) (node (node p1244 p1244) p1245)) (node (node p1244 p1244) p1245))) (node p1244 (node (node (node (node p1244 p1244) p1245) (node (node p1244 p1244) p1245)) (node (node p1244 p1244) p1245)))) p1231) (node (node p1229 p1229) p1232)) (node (node (node p1244 (node (node (node (node p1244 p1244) p1245) (node (node p1244 p1244) p1245)) (node (node p1244 p1244) p1245))) (node p1244 (node (node (node (node p1244 p1244) p1245) (node (node p1244 p1244) p1245)) (node (node p1244 p1244) p1245)))) p1231)) (node (node p1244 p1244) p1245)]
      rw [op_free hm1161 hm1178 hm1195 hm1212]
      have hn1229 := ref170 p1230 p1231 p1229 p1232 v1
      have hn1230 := ref171 p1230 p1231 p1229 p1232 v1
      have hn1231 := ref172 p1230 p1231 p1229 p1232 v1
      have hn1232 := ref173 p1230 p1231 p1229 p1232 v1
      rw [op_free hn1229 hn1230 hn1231 hn1232]
      have hn1233 := ref174 v1 p1230 p1231 p1229 p1232
      have hn1234 := ref175 v1 p1230 p1231 p1229 p1232
      have hn1235 := ref176 v1 p1230 p1231 p1229 p1232
      have hn1236 := ref177 v1 p1230 p1231 p1229 p1232
      rw [op_free hn1233 hn1234 hn1235 hn1236]
      have hn1237 := ref178 v1 p1230 p1231 p1229 p1232
      have hn1238 := ref179 v1 p1230 p1231 p1229 p1232
      have hn1239 := ref180 v1 p1230 p1231 p1229 p1232
      have hn1240 := ref181 v1 p1230 p1231 p1229 p1232
      rw [op_free hn1237 hn1238 hn1239 hn1240]
      rw [op_c1 v1 (node (node (node (node p1230 p1230) p1231) (node (node p1229 p1229) p1232)) (node (node p1230 p1230) p1231)) (node v1 p1230)]
    by_cases hm1241 : c4 p1190 v0
    · obtain ⟨p1246, p1247, ea1242, eb1243⟩ := c4_elim hm1241
      have e1244 := (ea1242).symm
      subst e1244
      have e1245 := (eb1243).symm
      subst e1245
      rw [op_c4 p1246 p1247 hm970 hm1071 hm1156]
      by_cases hm1246 : c1 v1 (node (node p1246 p1246) p1247)
      · obtain ⟨p1248, p1249, p1250, ea1247, eb1248⟩ := c1_elim hm1246
        have e1249 := (ea1247).symm
        subst e1249
        have e1250 := eb1248
        subst e1250
        rw [op_c1 (node (node p1246 p1246) p1247) p1249 p1250]
        have hn1251 := ref182 p1246 p1247 p1249
        have hn1252 := ref183 p1246 p1247 p1249
        have hn1253 := ref184 p1246 p1247 p1249
        have hn1254 := ref185 p1246 p1247 p1249
        rw [op_free hn1251 hn1252 hn1253 hn1254]
        have hn1255 := ref186 p1246 p1247 p1249 p1250
        have hn1256 := ref187 p1246 p1247 p1249 p1250
        have hn1257 := ref188 p1246 p1247 p1249 p1250
        have hn1258 := ref189 p1246 p1247 p1249 p1250
        rw [op_free hn1255 hn1256 hn1257 hn1258]
        have hn1259 := ref190 p1246 p1247 p1249 p1250
        have hn1260 := ref191 p1246 p1247 p1249 p1250
        have hn1261 := ref192 p1246 p1247 p1249 p1250
        have hn1262 := ref193 p1246 p1247 p1249 p1250
        rw [op_free hn1259 hn1260 hn1261 hn1262]
        rw [op_c1 (node (node (node (node p1246 p1246) p1247) (node (node p1249 p1249) p1250)) (node (node p1246 p1246) p1247)) (node p1246 (node (node (node (node p1246 p1246) p1247) (node (node p1246 p1246) p1247)) (node (node p1246 p1246) p1247))) p1249]
      by_cases hm1263 : c2 v1 (node (node p1246 p1246) p1247)
      · obtain ⟨p1251, p1252, p1253, p1254, ea1264, eb1265⟩ := c2_elim hm1263
        have e1266 := (ea1264).symm
        subst e1266
        have e1267 := Tr.node.inj eb1265
        have e1268 := e1267.1
        subst e1268
        have e1269 := (e1267.2).symm
        subst e1269
        rw [op_c2 p1251 (node p1246 p1246) p1253 p1254 hm1246]
        have hn1270 := ref194 p1246 p1253 p1251 p1254
        have hn1271 := ref195 p1246 p1253 p1251 p1254
        have hn1272 := ref196 p1246 p1253 p1251 p1254
        have hn1273 := ref197 p1246 p1253 p1251 p1254
        rw [op_free hn1270 hn1271 hn1272 hn1273]
        have hn1274 := ref198 p1251 p1246 p1253 p1254
        have hn1275 := ref199 p1251 p1246 p1253 p1254
        have hn1276 := ref200 p1251 p1246 p1253 p1254
        have hn1277 := ref201 p1251 p1246 p1253 p1254
        rw [op_free hn1274 hn1275 hn1276 hn1277]
        have hn1278 := ref202 p1251 p1246 p1253 p1254
        have hn1279 := ref203 p1251 p1246 p1253 p1254
        have hn1280 := ref204 p1251 p1246 p1253 p1254
        have hn1281 := ref205 p1251 p1246 p1253 p1254
        rw [op_free hn1278 hn1279 hn1280 hn1281]
        rw [op_c1 (node p1251 (node (node p1246 p1246) (node (node p1253 p1253) (node (node p1251 p1251) (node (node (node p1246 p1246) (node p1246 p1246)) p1254))))) (node p1246 (node (node (node (node p1246 p1246) (node (node p1253 p1253) (node (node p1251 p1251) (node (node (node p1246 p1246) (node p1246 p1246)) p1254)))) (node (node p1246 p1246) (node (node p1253 p1253) (node (node p1251 p1251) (node (node (node p1246 p1246) (node p1246 p1246)) p1254))))) (node (node p1246 p1246) (node (node p1253 p1253) (node (node p1251 p1251) (node (node (node p1246 p1246) (node p1246 p1246)) p1254)))))) p1253]
      by_cases hm1282 : c3 v1 (node (node p1246 p1246) p1247)
      · obtain ⟨p1255, p1256, p1257, p1258, ea1283, eb1284⟩ := c3_elim hm1282
        have e1285 := (ea1283).symm
        subst e1285
        have e1286 := Tr.node.inj eb1284
        have e1287 := Tr.node.inj e1286.1
        have e1288 := (e1287.1).symm
        subst e1288
        have e1289 := Tr.node.inj e1287.2
        have e1290 := Tr.node.inj e1289.1
        have e1291 := (e1290.1).symm
        subst e1291
        have e1292 := e1289.2
        subst e1292
        have e1293 := (e1286.2).symm
        subst e1293
        rw [op_c3 p1255 p1255 p1257 p1257 hm1246 hm1263]
        have hn1294 := ref206 p1255 p1257
        have hn1295 := ref207 p1255 p1257
        have hn1296 := ref208 p1255 p1257
        have hn1297 := ref209 p1255 p1257
        rw [op_free hn1294 hn1295 hn1296 hn1297]
        have hn1298 := ref210 p1255 p1257
        have hn1299 := ref211 p1255 p1257
        have hn1300 := ref212 p1255 p1257
        have hn1301 := ref213 p1255 p1257
        rw [op_free hn1298 hn1299 hn1300 hn1301]
        have hn1302 := ref214 p1255 p1257
        have hn1303 := ref215 p1255 p1257
        have hn1304 := ref216 p1255 p1257
        have hn1305 := ref217 p1255 p1257
        rw [op_free hn1302 hn1303 hn1304 hn1305]
        rw [op_c1 (node p1255 (node (node (node (node p1255 p1255) p1257) (node (node p1255 p1255) p1257)) (node (node p1255 p1255) p1257))) (node (node (node p1255 p1255) p1257) (node (node (node (node (node (node p1255 p1255) p1257) (node (node p1255 p1255) p1257)) (node (node p1255 p1255) p1257)) (node (node (node (node p1255 p1255) p1257) (node (node p1255 p1255) p1257)) (node (node p1255 p1255) p1257))) (node (node (node (node p1255 p1255) p1257) (node (node p1255 p1255) p1257)) (node (node p1255 p1255) p1257)))) p1255]
      by_cases hm1306 : c4 v1 (node (node p1246 p1246) p1247)
      · obtain ⟨p1259, p1260, ea1307, eb1308⟩ := c4_elim hm1306
        have e1309 := (ea1307).symm
        subst e1309
        have e1310 := Tr.node.inj eb1308
        have e1311 := e1310.1
        subst e1311
        have e1312 := (e1310.2).symm
        subst e1312
        rw [op_c4 (node p1246 p1246) p1260 hm1246 hm1263 hm1282]
        have hn1313 := ref218 p1246 p1260
        have hn1314 := ref219 p1246 p1260
        have hn1315 := ref220 p1246 p1260
        have hn1316 := ref221 p1246 p1260
        rw [op_free hn1313 hn1314 hn1315 hn1316]
        have hn1317 := ref222 p1246 p1260
        have hn1318 := ref223 p1246 p1260
        have hn1319 := ref224 p1246 p1260
        have hn1320 := ref225 p1246 p1260
        rw [op_free hn1317 hn1318 hn1319 hn1320]
        have hn1321 := ref226 p1246 p1260
        have hn1322 := ref227 p1246 p1260
        have hn1323 := ref228 p1246 p1260
        have hn1324 := ref229 p1246 p1260
        rw [op_free hn1321 hn1322 hn1323 hn1324]
        rw [op_c1 (node (node p1246 p1246) (node (node p1246 p1246) (node (node (node (node (node p1246 p1246) (node p1246 p1246)) p1260) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)))) (node p1246 (node (node (node (node p1246 p1246) (node (node (node (node (node p1246 p1246) (node p1246 p1246)) p1260) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)) (node (node (node p1246 p1246) (node p1246 p1246)) p1260))) (node (node p1246 p1246) (node (node (node (node (node p1246 p1246) (node p1246 p1246)) p1260) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)))) (node (node p1246 p1246) (node (node (node (node (node p1246 p1246) (node p1246 p1246)) p1260) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)) (node (node (node p1246 p1246) (node p1246 p1246)) p1260))))) (node (node (node p1246 p1246) (node p1246 p1246)) p1260)]
      rw [op_free hm1246 hm1263 hm1282 hm1306]
      have hn1325 := ref230 p1246 p1247 v1
      have hn1326 := ref231 p1246 p1247 v1
      have hn1327 := ref232 p1246 p1247 v1
      have hn1328 := ref233 p1246 p1247 v1
      rw [op_free hn1325 hn1326 hn1327 hn1328]
      have hn1329 := ref234 v1 p1246 p1247
      have hn1330 := ref235 v1 p1246 p1247
      have hn1331 := ref236 v1 p1246 p1247
      have hn1332 := ref237 v1 p1246 p1247
      rw [op_free hn1329 hn1330 hn1331 hn1332]
      have hn1333 := ref238 v1 p1246 p1247
      have hn1334 := ref239 v1 p1246 p1247
      have hn1335 := ref240 v1 p1246 p1247
      have hn1336 := ref241 v1 p1246 p1247
      rw [op_free hn1333 hn1334 hn1335 hn1336]
      rw [op_c1 v1 (node p1246 (node (node (node (node p1246 p1246) p1247) (node (node p1246 p1246) p1247)) (node (node p1246 p1246) p1247))) (node v1 (node (node p1246 p1246) p1247))]
    rw [op_free hm970 hm1071 hm1156 hm1241]
    by_cases hm1337 : c1 v1 (node p1190 v0)
    · obtain ⟨p1261, p1262, p1263, ea1338, eb1339⟩ := c1_elim hm1337
      have e1340 := (ea1338).symm
      subst e1340
      have e1341 := eb1339
      subst e1341
      rw [op_c1 (node p1190 v0) p1262 p1263]
      have hn1342 := ref5 v0 p1262
      have hn1343 := ref6 v0 p1262
      have hn1344 := ref7 v0 p1262
      have hn1345 := ref8 v0 p1262
      rw [op_free hn1342 hn1343 hn1344 hn1345]
      by_cases hm1346 : c1 (node (node (node p1190 v0) (node (node p1262 p1262) p1263)) (node p1190 v0)) (node (node v0 v0) p1262)
      · obtain ⟨p1264, p1265, p1266, ea1347, eb1348⟩ := c1_elim hm1346
        have e1349 := Tr.node.inj ea1347
        have e1350 := Tr.node.inj e1349.1
        have e1351 := e1350.1
        subst e1351
        have e1352 := Tr.node.inj e1350.2
        have e1353 := Tr.node.inj e1352.1
        have e1354 := e1353.1
        subst e1354
        have e1355 := e1352.2
        subst e1355
        have e1356 := Tr.node.inj eb1348
        have e1357 := e1356.1
        subst e1357
        have e1358 := (e1356.2).symm
        subst e1358
        rw [op_c1 (node (node v0 v0) v0) v0 p1263]
        have hn1359 := ref242 v0 p1263
        have hn1360 := ref243 v0 p1263
        have hn1361 := ref244 v0 p1263
        have hn1362 := ref245 v0 p1263
        rw [op_free hn1359 hn1360 hn1361 hn1362]
        have hn1363 := ref246 v0 p1263
        have hn1364 := ref247 v0 p1263
        rw [op_c3 v0 v0 v0 p1263 hn1363 hn1364]
      have hn1365 := ref248 p1190 v0 p1262 p1263
      have hn1366 := ref249 p1190 v0 p1262 p1263
      have hn1367 := ref250 p1190 v0 p1262 p1263
      rw [op_free hm1346 hn1365 hn1366 hn1367]
      have hn1368 := ref251 p1190 v0 p1262 p1263
      have hn1369 := ref252 p1190 v0 p1262 p1263
      have hn1370 := ref253 p1190 v0 p1262 p1263
      have hn1371 := ref254 p1190 v0 p1262 p1263
      rw [op_free hn1368 hn1369 hn1370 hn1371]
      rw [op_c1 (node (node (node p1190 v0) (node (node p1262 p1262) p1263)) (node p1190 v0)) v0 p1262]
    by_cases hm1372 : c2 v1 (node p1190 v0)
    · obtain ⟨p1267, p1268, p1269, p1270, ea1373, eb1374⟩ := c2_elim hm1372
      have e1375 := (ea1373).symm
      subst e1375
      have e1376 := Tr.node.inj eb1374
      have e1377 := e1376.1
      subst e1377
      have e1378 := (e1376.2).symm
      subst e1378
      rw [op_c2 p1267 p1190 p1269 p1270 hm1337]
      have hn1379 := ref255 p1269 p1267 p1190 p1270
      have hn1380 := ref256 p1269 p1267 p1190 p1270
      have hn1381 := ref257 p1269 p1267 p1190 p1270
      have hn1382 := ref258 p1269 p1267 p1190 p1270
      rw [op_free hn1379 hn1380 hn1381 hn1382]
      have hn1383 := ref259 p1267 p1190 p1269 p1270
      have hn1384 := ref260 p1267 p1190 p1269 p1270
      have hn1385 := ref261 p1267 p1190 p1269 p1270
      have hn1386 := ref262 p1267 p1190 p1269 p1270
      rw [op_free hn1383 hn1384 hn1385 hn1386]
      have hn1387 := ref263 p1267 p1190 p1269 p1270
      have hn1388 := ref264 p1267 p1190 p1269 p1270
      have hn1389 := ref265 p1267 p1190 p1269 p1270
      have hn1390 := ref266 p1267 p1190 p1269 p1270
      rw [op_free hn1387 hn1388 hn1389 hn1390]
      rw [op_c1 (node p1267 (node p1190 (node (node p1269 p1269) (node (node p1267 p1267) (node (node p1190 p1190) p1270))))) (node (node p1269 p1269) (node (node p1267 p1267) (node (node p1190 p1190) p1270))) p1269]
    by_cases hm1391 : c3 v1 (node p1190 v0)
    · obtain ⟨p1271, p1272, p1273, p1274, ea1392, eb1393⟩ := c3_elim hm1391
      have e1394 := (ea1392).symm
      subst e1394
      have e1395 := Tr.node.inj eb1393
      have e1396 := (e1395.1).symm
      subst e1396
      have e1397 := (e1395.2).symm
      subst e1397
      rw [op_c3 p1271 p1272 p1273 p1274 hm1337 hm1372]
      have hn1398 := ref267 p1272 p1273
      have hn1399 := ref268 p1272 p1273
      have hn1400 := ref269 p1272 p1273
      have hn1401 := ref270 p1272 p1273
      rw [op_free hn1398 hn1399 hn1400 hn1401]
      have hn1402 := ref271 p1271 p1272 p1273 p1274
      have hn1403 := ref272 p1271 p1272 p1273 p1274
      have hn1404 := ref273 p1271 p1272 p1273 p1274
      have hn1405 := ref274 p1271 p1272 p1273 p1274
      rw [op_free hn1402 hn1403 hn1404 hn1405]
      have hn1406 := ref275 p1271 p1272 p1273 p1274
      have hn1407 := ref276 p1271 p1272 p1273 p1274
      have hn1408 := ref277 p1271 p1272 p1273 p1274
      have hn1409 := ref278 p1271 p1272 p1273 p1274
      rw [op_free hn1406 hn1407 hn1408 hn1409]
      rw [op_c1 (node p1271 (node (node (node (node p1272 p1272) p1273) (node (node p1271 p1271) p1274)) (node (node p1272 p1272) p1273))) (node (node p1272 p1272) p1273) p1272]
    by_cases hm1410 : c4 v1 (node p1190 v0)
    · obtain ⟨p1275, p1276, ea1411, eb1412⟩ := c4_elim hm1410
      have e1413 := (ea1411).symm
      subst e1413
      have e1414 := Tr.node.inj eb1412
      have e1415 := e1414.1
      subst e1415
      have e1416 := (e1414.2).symm
      subst e1416
      rw [op_c4 p1190 p1276 hm1337 hm1372 hm1391]
      have hn1417 := ref279 p1190 p1276
      have hn1418 := ref280 p1190 p1276
      have hn1419 := ref281 p1190 p1276
      have hn1420 := ref282 p1190 p1276
      rw [op_free hn1417 hn1418 hn1419 hn1420]
      have hn1421 := ref283 p1190 p1276
      have hn1422 := ref284 p1190 p1276
      have hn1423 := ref285 p1190 p1276
      have hn1424 := ref286 p1190 p1276
      rw [op_free hn1421 hn1422 hn1423 hn1424]
      have hn1425 := ref287 p1190 p1276
      have hn1426 := ref288 p1190 p1276
      have hn1427 := ref289 p1190 p1276
      have hn1428 := ref290 p1190 p1276
      rw [op_free hn1425 hn1426 hn1427 hn1428]
      rw [op_c1 (node p1190 (node p1190 (node (node (node (node p1190 p1190) p1276) (node (node p1190 p1190) p1276)) (node (node p1190 p1190) p1276)))) (node (node (node (node p1190 p1190) p1276) (node (node p1190 p1190) p1276)) (node (node p1190 p1190) p1276)) (node (node p1190 p1190) p1276)]
    rw [op_free hm1337 hm1372 hm1391 hm1410]
    have hn1429 := ref291 v0 v1 p1190
    have hn1430 := ref292 v0 v1 p1190
    have hn1431 := ref293 v0 v1 p1190
    have hn1432 := ref294 v0 v1 p1190
    rw [op_free hn1429 hn1430 hn1431 hn1432]
    have hn1433 := ref295 v1 v0 p1190
    have hn1434 := ref296 v1 v0 p1190
    have hn1435 := ref297 v1 v0 p1190
    have hn1436 := ref298 v1 v0 p1190
    rw [op_free hn1433 hn1434 hn1435 hn1436]
    have hn1437 := ref299 v1 v0 p1190
    have hn1438 := ref300 v1 v0 p1190
    have hn1439 := ref301 v1 v0 p1190
    have hn1440 := ref302 v1 v0 p1190
    rw [op_free hn1437 hn1438 hn1439 hn1440]
    rw [op_c1 v1 v0 (node v1 (node p1190 v0))]
  by_cases hm1441 : c4 v3 v2
  · obtain ⟨p1277, p1278, ea1442, eb1443⟩ := c4_elim hm1441
    have e1444 := (ea1442).symm
    subst e1444
    have e1445 := (eb1443).symm
    subst e1445
    rw [op_c4 p1277 p1278 hm13 hm489 hm965]
    by_cases hm1446 : c1 (node (node p1277 p1277) p1278) v0
    · obtain ⟨p1279, p1280, p1281, ea1447, eb1448⟩ := c1_elim hm1446
      have e1449 := Tr.node.inj ea1447
      have e1450 := Tr.node.inj e1449.1
      have e1451 := e1450.1
      subst e1451
      have e1452 := (e1450.2).symm
      subst e1452
      have e1453 := (e1449.2).symm
      subst e1453
      have e1454 := (eb1448).symm
      subst e1454
      rw [op_c1 (node (node p1280 p1280) p1281) p1280 p1281]
      by_cases hm1455 : c1 v1 p1280
      · obtain ⟨p1282, p1283, p1284, ea1456, eb1457⟩ := c1_elim hm1455
        have e1458 := (ea1456).symm
        subst e1458
        have e1459 := eb1457
        subst e1459
        rw [op_c1 p1280 p1283 p1284]
        have hn1460 := ref303 p1280 p1281 p1283
        have hn1461 := ref304 p1280 p1281 p1283
        have hn1462 := ref305 p1280 p1281 p1283
        have hn1463 := ref306 p1280 p1281 p1283
        rw [op_free hn1460 hn1461 hn1462 hn1463]
        have hn1464 := ref307 p1280 p1283 p1284 p1281
        have hn1465 := ref308 p1280 p1283 p1284 p1281
        have hn1466 := ref309 p1280 p1283 p1284 p1281
        have hn1467 := ref310 p1280 p1283 p1284 p1281
        rw [op_free hn1464 hn1465 hn1466 hn1467]
        have hn1468 := ref311 p1280 p1283 p1284 p1281
        have hn1469 := ref312 p1280 p1283 p1284 p1281
        have hn1470 := ref313 p1280 p1283 p1284 p1281
        have hn1471 := ref314 p1280 p1283 p1284 p1281
        rw [op_free hn1468 hn1469 hn1470 hn1471]
        rw [op_c1 (node (node p1280 (node (node p1283 p1283) p1284)) p1280) (node (node p1280 p1280) p1281) p1283]
      by_cases hm1472 : c2 v1 p1280
      · obtain ⟨p1285, p1286, p1287, p1288, ea1473, eb1474⟩ := c2_elim hm1472
        have e1475 := (ea1473).symm
        subst e1475
        have e1476 := (eb1474).symm
        subst e1476
        rw [op_c2 p1285 p1286 p1287 p1288 hm1455]
        have hn1477 := ref315 p1286 p1287 p1285 p1288 p1281
        have hn1478 := ref316 p1286 p1287 p1285 p1288 p1281
        have hn1479 := ref317 p1286 p1287 p1285 p1288 p1281
        have hn1480 := ref318 p1286 p1287 p1285 p1288 p1281
        rw [op_free hn1477 hn1478 hn1479 hn1480]
        have hn1481 := ref319 p1285 p1286 p1287 p1288 p1281
        have hn1482 := ref320 p1285 p1286 p1287 p1288 p1281
        have hn1483 := ref321 p1285 p1286 p1287 p1288 p1281
        have hn1484 := ref322 p1285 p1286 p1287 p1288 p1281
        rw [op_free hn1481 hn1482 hn1483 hn1484]
        have hn1485 := ref323 p1285 p1286 p1287 p1288 p1281
        have hn1486 := ref324 p1285 p1286 p1287 p1288 p1281
        have hn1487 := ref325 p1285 p1286 p1287 p1288 p1281
        have hn1488 := ref326 p1285 p1286 p1287 p1288 p1281
        rw [op_free hn1485 hn1486 hn1487 hn1488]
        rw [op_c1 (node p1285 (node p1286 (node (node p1287 p1287) (node (node p1285 p1285) (node (node p1286 p1286) p1288))))) (node (node (node p1286 (node (node p1287 p1287) (node (node p1285 p1285) (node (node p1286 p1286) p1288)))) (node p1286 (node (node p1287 p1287) (node (node p1285 p1285) (node (node p1286 p1286) p1288))))) p1281) p1287]
      by_cases hm1489 : c3 v1 p1280
      · obtain ⟨p1289, p1290, p1291, p1292, ea1490, eb1491⟩ := c3_elim hm1489
        have e1492 := (ea1490).symm
        subst e1492
        have e1493 := (eb1491).symm
        subst e1493
        rw [op_c3 p1289 p1290 p1291 p1292 hm1455 hm1472]
        have hn1494 := ref327 p1290 p1291 p1289 p1292 p1281
        have hn1495 := ref328 p1290 p1291 p1289 p1292 p1281
        have hn1496 := ref329 p1290 p1291 p1289 p1292 p1281
        have hn1497 := ref330 p1290 p1291 p1289 p1292 p1281
        rw [op_free hn1494 hn1495 hn1496 hn1497]
        have hn1498 := ref331 p1289 p1290 p1291 p1292 p1281
        have hn1499 := ref332 p1289 p1290 p1291 p1292 p1281
        have hn1500 := ref333 p1289 p1290 p1291 p1292 p1281
        have hn1501 := ref334 p1289 p1290 p1291 p1292 p1281
        rw [op_free hn1498 hn1499 hn1500 hn1501]
        have hn1502 := ref335 p1289 p1290 p1291 p1292 p1281
        have hn1503 := ref336 p1289 p1290 p1291 p1292 p1281
        have hn1504 := ref337 p1289 p1290 p1291 p1292 p1281
        have hn1505 := ref338 p1289 p1290 p1291 p1292 p1281
        rw [op_free hn1502 hn1503 hn1504 hn1505]
        rw [op_c1 (node p1289 (node (node (node (node p1290 p1290) p1291) (node (node p1289 p1289) p1292)) (node (node p1290 p1290) p1291))) (node (node (node (node (node (node p1290 p1290) p1291) (node (node p1289 p1289) p1292)) (node (node p1290 p1290) p1291)) (node (node (node (node p1290 p1290) p1291) (node (node p1289 p1289) p1292)) (node (node p1290 p1290) p1291))) p1281) p1290]
      by_cases hm1506 : c4 v1 p1280
      · obtain ⟨p1293, p1294, ea1507, eb1508⟩ := c4_elim hm1506
        have e1509 := (ea1507).symm
        subst e1509
        have e1510 := (eb1508).symm
        subst e1510
        rw [op_c4 p1293 p1294 hm1455 hm1472 hm1489]
        have hn1511 := ref339 p1293 p1294 p1281
        have hn1512 := ref340 p1293 p1294 p1281
        have hn1513 := ref341 p1293 p1294 p1281
        have hn1514 := ref342 p1293 p1294 p1281
        rw [op_free hn1511 hn1512 hn1513 hn1514]
        have hn1515 := ref343 p1293 p1294 p1281
        have hn1516 := ref344 p1293 p1294 p1281
        have hn1517 := ref345 p1293 p1294 p1281
        have hn1518 := ref346 p1293 p1294 p1281
        rw [op_free hn1515 hn1516 hn1517 hn1518]
        have hn1519 := ref347 p1293 p1294 p1281
        have hn1520 := ref348 p1293 p1294 p1281
        have hn1521 := ref349 p1293 p1294 p1281
        have hn1522 := ref350 p1293 p1294 p1281
        rw [op_free hn1519 hn1520 hn1521 hn1522]
        rw [op_c1 (node p1293 (node p1293 (node (node (node (node p1293 p1293) p1294) (node (node p1293 p1293) p1294)) (node (node p1293 p1293) p1294)))) (node (node (node p1293 (node (node (node (node p1293 p1293) p1294) (node (node p1293 p1293) p1294)) (node (node p1293 p1293) p1294))) (node p1293 (node (node (node (node p1293 p1293) p1294) (node (node p1293 p1293) p1294)) (node (node p1293 p1293) p1294)))) p1281) (node (node p1293 p1293) p1294)]
      rw [op_free hm1455 hm1472 hm1489 hm1506]
      have hn1523 := ref351 p1280 p1281 v1
      have hn1524 := ref352 p1280 p1281 v1
      have hn1525 := ref353 p1280 p1281 v1
      have hn1526 := ref354 p1280 p1281 v1
      rw [op_free hn1523 hn1524 hn1525 hn1526]
      have hn1527 := ref355 v1 p1280 p1281
      have hn1528 := ref356 v1 p1280 p1281
      have hn1529 := ref357 v1 p1280 p1281
      have hn1530 := ref358 v1 p1280 p1281
      rw [op_free hn1527 hn1528 hn1529 hn1530]
      have hn1531 := ref359 v1 p1280 p1281
      have hn1532 := ref360 v1 p1280 p1281
      have hn1533 := ref361 v1 p1280 p1281
      have hn1534 := ref362 v1 p1280 p1281
      rw [op_free hn1531 hn1532 hn1533 hn1534]
      rw [op_c1 v1 (node (node p1280 p1280) p1281) (node v1 p1280)]
    by_cases hm1535 : c2 (node (node p1277 p1277) p1278) v0
    · obtain ⟨p1295, p1296, p1297, p1298, ea1536, eb1537⟩ := c2_elim hm1535
      have e1538 := Tr.node.inj ea1536
      have e1539 := e1538.1
      subst e1539
      have e1540 := (e1538.2).symm
      subst e1540
      have e1541 := (eb1537).symm
      subst e1541
      rw [op_c2 (node p1277 p1277) p1296 p1297 p1298 hm1446]
      by_cases hm1542 : c1 v1 p1297
      · obtain ⟨p1299, p1300, p1301, ea1543, eb1544⟩ := c1_elim hm1542
        have e1545 := (ea1543).symm
        subst e1545
        have e1546 := eb1544
        subst e1546
        rw [op_c1 p1297 p1300 p1301]
        have hn1547 := ref363 p1296 p1297 p1277 p1298 p1300
        have hn1548 := ref364 p1296 p1297 p1277 p1298 p1300
        have hn1549 := ref365 p1296 p1297 p1277 p1298 p1300
        have hn1550 := ref366 p1296 p1297 p1277 p1298 p1300
        rw [op_free hn1547 hn1548 hn1549 hn1550]
        have hn1551 := ref367 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1552 := ref368 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1553 := ref369 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1554 := ref370 p1297 p1300 p1301 p1296 p1277 p1298
        rw [op_free hn1551 hn1552 hn1553 hn1554]
        have hn1555 := ref371 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1556 := ref372 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1557 := ref373 p1297 p1300 p1301 p1296 p1277 p1298
        have hn1558 := ref374 p1297 p1300 p1301 p1296 p1277 p1298
        rw [op_free hn1555 hn1556 hn1557 hn1558]
        rw [op_c1 (node (node p1297 (node (node p1300 p1300) p1301)) p1297) (node p1296 (node (node p1297 p1297) (node (node (node p1277 p1277) (node p1277 p1277)) (node (node p1296 p1296) p1298)))) p1300]
      by_cases hm1559 : c2 v1 p1297
      · obtain ⟨p1302, p1303, p1304, p1305, ea1560, eb1561⟩ := c2_elim hm1559
        have e1562 := (ea1560).symm
        subst e1562
        have e1563 := (eb1561).symm
        subst e1563
        rw [op_c2 p1302 p1303 p1304 p1305 hm1542]
        have hn1564 := ref375 p1296 p1303 p1304 p1302 p1305 p1277 p1298
        have hn1565 := ref376 p1296 p1303 p1304 p1302 p1305 p1277 p1298
        have hn1566 := ref377 p1296 p1303 p1304 p1302 p1305 p1277 p1298
        have hn1567 := ref378 p1296 p1303 p1304 p1302 p1305 p1277 p1298
        rw [op_free hn1564 hn1565 hn1566 hn1567]
        have hn1568 := ref379 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1569 := ref380 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1570 := ref381 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1571 := ref382 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        rw [op_free hn1568 hn1569 hn1570 hn1571]
        have hn1572 := ref383 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1573 := ref384 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1574 := ref385 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        have hn1575 := ref386 p1302 p1303 p1304 p1305 p1296 p1277 p1298
        rw [op_free hn1572 hn1573 hn1574 hn1575]
        rw [op_c1 (node p1302 (node p1303 (node (node p1304 p1304) (node (node p1302 p1302) (node (node p1303 p1303) p1305))))) (node p1296 (node (node (node p1303 (node (node p1304 p1304) (node (node p1302 p1302) (node (node p1303 p1303) p1305)))) (node p1303 (node (node p1304 p1304) (node (node p1302 p1302) (node (node p1303 p1303) p1305))))) (node (node (node p1277 p1277) (node p1277 p1277)) (node (node p1296 p1296) p1298)))) p1304]
      by_cases hm1576 : c3 v1 p1297
      · obtain ⟨p1306, p1307, p1308, p1309, ea1577, eb1578⟩ := c3_elim hm1576
        have e1579 := (ea1577).symm
        subst e1579
        have e1580 := (eb1578).symm
        subst e1580
        rw [op_c3 p1306 p1307 p1308 p1309 hm1542 hm1559]
        have hn1581 := ref387 p1296 p1307 p1308 p1306 p1309 p1277 p1298
        have hn1582 := ref388 p1296 p1307 p1308 p1306 p1309 p1277 p1298
        have hn1583 := ref389 p1296 p1307 p1308 p1306 p1309 p1277 p1298
        have hn1584 := ref390 p1296 p1307 p1308 p1306 p1309 p1277 p1298
        rw [op_free hn1581 hn1582 hn1583 hn1584]
        have hn1585 := ref391 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1586 := ref392 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1587 := ref393 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1588 := ref394 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        rw [op_free hn1585 hn1586 hn1587 hn1588]
        have hn1589 := ref395 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1590 := ref396 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1591 := ref397 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        have hn1592 := ref398 p1306 p1307 p1308 p1309 p1296 p1277 p1298
        rw [op_free hn1589 hn1590 hn1591 hn1592]
        rw [op_c1 (node p1306 (node (node (node (node p1307 p1307) p1308) (node (node p1306 p1306) p1309)) (node (node p1307 p1307) p1308))) (node p1296 (node (node (node (node (node (node p1307 p1307) p1308) (node (node p1306 p1306) p1309)) (node (node p1307 p1307) p1308)) (node (node (node (node p1307 p1307) p1308) (node (node p1306 p1306) p1309)) (node (node p1307 p1307) p1308))) (node (node (node p1277 p1277) (node p1277 p1277)) (node (node p1296 p1296) p1298)))) p1307]
      by_cases hm1593 : c4 v1 p1297
      · obtain ⟨p1310, p1311, ea1594, eb1595⟩ := c4_elim hm1593
        have e1596 := (ea1594).symm
        subst e1596
        have e1597 := (eb1595).symm
        subst e1597
        rw [op_c4 p1310 p1311 hm1542 hm1559 hm1576]
        have hn1598 := ref399 p1296 p1310 p1311 p1277 p1298
        have hn1599 := ref400 p1296 p1310 p1311 p1277 p1298
        have hn1600 := ref401 p1296 p1310 p1311 p1277 p1298
        have hn1601 := ref402 p1296 p1310 p1311 p1277 p1298
        rw [op_free hn1598 hn1599 hn1600 hn1601]
        have hn1602 := ref403 p1310 p1311 p1296 p1277 p1298
        have hn1603 := ref404 p1310 p1311 p1296 p1277 p1298
        have hn1604 := ref405 p1310 p1311 p1296 p1277 p1298
        have hn1605 := ref406 p1310 p1311 p1296 p1277 p1298
        rw [op_free hn1602 hn1603 hn1604 hn1605]
        have hn1606 := ref407 p1310 p1311 p1296 p1277 p1298
        have hn1607 := ref408 p1310 p1311 p1296 p1277 p1298
        have hn1608 := ref409 p1310 p1311 p1296 p1277 p1298
        have hn1609 := ref410 p1310 p1311 p1296 p1277 p1298
        rw [op_free hn1606 hn1607 hn1608 hn1609]
        rw [op_c1 (node p1310 (node p1310 (node (node (node (node p1310 p1310) p1311) (node (node p1310 p1310) p1311)) (node (node p1310 p1310) p1311)))) (node p1296 (node (node (node p1310 (node (node (node (node p1310 p1310) p1311) (node (node p1310 p1310) p1311)) (node (node p1310 p1310) p1311))) (node p1310 (node (node (node (node p1310 p1310) p1311) (node (node p1310 p1310) p1311)) (node (node p1310 p1310) p1311)))) (node (node (node p1277 p1277) (node p1277 p1277)) (node (node p1296 p1296) p1298)))) (node (node p1310 p1310) p1311)]
      rw [op_free hm1542 hm1559 hm1576 hm1593]
      have hn1610 := ref411 p1296 p1297 p1277 p1298 v1
      have hn1611 := ref412 p1296 p1297 p1277 p1298 v1
      have hn1612 := ref413 p1296 p1297 p1277 p1298 v1
      have hn1613 := ref414 p1296 p1297 p1277 p1298 v1
      rw [op_free hn1610 hn1611 hn1612 hn1613]
      have hn1614 := ref415 v1 p1296 p1297 p1277 p1298
      have hn1615 := ref416 v1 p1296 p1297 p1277 p1298
      have hn1616 := ref417 v1 p1296 p1297 p1277 p1298
      have hn1617 := ref418 v1 p1296 p1297 p1277 p1298
      rw [op_free hn1614 hn1615 hn1616 hn1617]
      have hn1618 := ref419 v1 p1296 p1297 p1277 p1298
      have hn1619 := ref420 v1 p1296 p1297 p1277 p1298
      have hn1620 := ref421 v1 p1296 p1297 p1277 p1298
      have hn1621 := ref422 v1 p1296 p1297 p1277 p1298
      rw [op_free hn1618 hn1619 hn1620 hn1621]
      rw [op_c1 v1 (node p1296 (node (node p1297 p1297) (node (node (node p1277 p1277) (node p1277 p1277)) (node (node p1296 p1296) p1298)))) (node v1 p1297)]
    by_cases hm1622 : c3 (node (node p1277 p1277) p1278) v0
    · obtain ⟨p1312, p1313, p1314, p1315, ea1623, eb1624⟩ := c3_elim hm1622
      have e1625 := Tr.node.inj ea1623
      have e1626 := e1625.1
      subst e1626
      have e1627 := (e1625.2).symm
      subst e1627
      have e1628 := (eb1624).symm
      subst e1628
      rw [op_c3 (node p1277 p1277) p1313 p1314 p1315 hm1446 hm1535]
      by_cases hm1629 : c1 v1 p1313
      · obtain ⟨p1316, p1317, p1318, ea1630, eb1631⟩ := c1_elim hm1629
        have e1632 := (ea1630).symm
        subst e1632
        have e1633 := eb1631
        subst e1633
        rw [op_c1 p1313 p1317 p1318]
        have hn1634 := ref423 p1313 p1314 p1277 p1315 p1317
        have hn1635 := ref424 p1313 p1314 p1277 p1315 p1317
        have hn1636 := ref425 p1313 p1314 p1277 p1315 p1317
        have hn1637 := ref426 p1313 p1314 p1277 p1315 p1317
        rw [op_free hn1634 hn1635 hn1636 hn1637]
        have hn1638 := ref427 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1639 := ref428 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1640 := ref429 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1641 := ref430 p1313 p1317 p1318 p1314 p1277 p1315
        rw [op_free hn1638 hn1639 hn1640 hn1641]
        have hn1642 := ref431 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1643 := ref432 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1644 := ref433 p1313 p1317 p1318 p1314 p1277 p1315
        have hn1645 := ref434 p1313 p1317 p1318 p1314 p1277 p1315
        rw [op_free hn1642 hn1643 hn1644 hn1645]
        rw [op_c1 (node (node p1313 (node (node p1317 p1317) p1318)) p1313) (node (node (node (node p1313 p1313) p1314) (node (node (node p1277 p1277) (node p1277 p1277)) p1315)) (node (node p1313 p1313) p1314)) p1317]
      by_cases hm1646 : c2 v1 p1313
      · obtain ⟨p1319, p1320, p1321, p1322, ea1647, eb1648⟩ := c2_elim hm1646
        have e1649 := (ea1647).symm
        subst e1649
        have e1650 := (eb1648).symm
        subst e1650
        rw [op_c2 p1319 p1320 p1321 p1322 hm1629]
        have hn1651 := ref435 p1320 p1321 p1319 p1322 p1314 p1277 p1315
        have hn1652 := ref436 p1320 p1321 p1319 p1322 p1314 p1277 p1315
        have hn1653 := ref437 p1320 p1321 p1319 p1322 p1314 p1277 p1315
        have hn1654 := ref438 p1320 p1321 p1319 p1322 p1314 p1277 p1315
        rw [op_free hn1651 hn1652 hn1653 hn1654]
        have hn1655 := ref439 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1656 := ref440 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1657 := ref441 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1658 := ref442 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        rw [op_free hn1655 hn1656 hn1657 hn1658]
        have hn1659 := ref443 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1660 := ref444 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1661 := ref445 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        have hn1662 := ref446 p1319 p1320 p1321 p1322 p1314 p1277 p1315
        rw [op_free hn1659 hn1660 hn1661 hn1662]
        rw [op_c1 (node p1319 (node p1320 (node (node p1321 p1321) (node (node p1319 p1319) (node (node p1320 p1320) p1322))))) (node (node (node (node (node p1320 (node (node p1321 p1321) (node (node p1319 p1319) (node (node p1320 p1320) p1322)))) (node p1320 (node (node p1321 p1321) (node (node p1319 p1319) (node (node p1320 p1320) p1322))))) p1314) (node (node (node p1277 p1277) (node p1277 p1277)) p1315)) (node (node (node p1320 (node (node p1321 p1321) (node (node p1319 p1319) (node (node p1320 p1320) p1322)))) (node p1320 (node (node p1321 p1321) (node (node p1319 p1319) (node (node p1320 p1320) p1322))))) p1314)) p1321]
      by_cases hm1663 : c3 v1 p1313
      · obtain ⟨p1323, p1324, p1325, p1326, ea1664, eb1665⟩ := c3_elim hm1663
        have e1666 := (ea1664).symm
        subst e1666
        have e1667 := (eb1665).symm
        subst e1667
        rw [op_c3 p1323 p1324 p1325 p1326 hm1629 hm1646]
        have hn1668 := ref447 p1324 p1325 p1323 p1326 p1314 p1277 p1315
        have hn1669 := ref448 p1324 p1325 p1323 p1326 p1314 p1277 p1315
        have hn1670 := ref449 p1324 p1325 p1323 p1326 p1314 p1277 p1315
        have hn1671 := ref450 p1324 p1325 p1323 p1326 p1314 p1277 p1315
        rw [op_free hn1668 hn1669 hn1670 hn1671]
        have hn1672 := ref451 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1673 := ref452 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1674 := ref453 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1675 := ref454 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        rw [op_free hn1672 hn1673 hn1674 hn1675]
        have hn1676 := ref455 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1677 := ref456 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1678 := ref457 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        have hn1679 := ref458 p1323 p1324 p1325 p1326 p1314 p1277 p1315
        rw [op_free hn1676 hn1677 hn1678 hn1679]
        rw [op_c1 (node p1323 (node (node (node (node p1324 p1324) p1325) (node (node p1323 p1323) p1326)) (node (node p1324 p1324) p1325))) (node (node (node (node (node (node (node (node p1324 p1324) p1325) (node (node p1323 p1323) p1326)) (node (node p1324 p1324) p1325)) (node (node (node (node p1324 p1324) p1325) (node (node p1323 p1323) p1326)) (node (node p1324 p1324) p1325))) p1314) (node (node (node p1277 p1277) (node p1277 p1277)) p1315)) (node (node (node (node (node (node p1324 p1324) p1325) (node (node p1323 p1323) p1326)) (node (node p1324 p1324) p1325)) (node (node (node (node p1324 p1324) p1325) (node (node p1323 p1323) p1326)) (node (node p1324 p1324) p1325))) p1314)) p1324]
      by_cases hm1680 : c4 v1 p1313
      · obtain ⟨p1327, p1328, ea1681, eb1682⟩ := c4_elim hm1680
        have e1683 := (ea1681).symm
        subst e1683
        have e1684 := (eb1682).symm
        subst e1684
        rw [op_c4 p1327 p1328 hm1629 hm1646 hm1663]
        have hn1685 := ref459 p1327 p1328 p1314 p1277 p1315
        have hn1686 := ref460 p1327 p1328 p1314 p1277 p1315
        have hn1687 := ref461 p1327 p1328 p1314 p1277 p1315
        have hn1688 := ref462 p1327 p1328 p1314 p1277 p1315
        rw [op_free hn1685 hn1686 hn1687 hn1688]
        have hn1689 := ref463 p1327 p1328 p1314 p1277 p1315
        have hn1690 := ref464 p1327 p1328 p1314 p1277 p1315
        have hn1691 := ref465 p1327 p1328 p1314 p1277 p1315
        have hn1692 := ref466 p1327 p1328 p1314 p1277 p1315
        rw [op_free hn1689 hn1690 hn1691 hn1692]
        have hn1693 := ref467 p1327 p1328 p1314 p1277 p1315
        have hn1694 := ref468 p1327 p1328 p1314 p1277 p1315
        have hn1695 := ref469 p1327 p1328 p1314 p1277 p1315
        have hn1696 := ref470 p1327 p1328 p1314 p1277 p1315
        rw [op_free hn1693 hn1694 hn1695 hn1696]
        rw [op_c1 (node p1327 (node p1327 (node (node (node (node p1327 p1327) p1328) (node (node p1327 p1327) p1328)) (node (node p1327 p1327) p1328)))) (node (node (node (node (node p1327 (node (node (node (node p1327 p1327) p1328) (node (node p1327 p1327) p1328)) (node (node p1327 p1327) p1328))) (node p1327 (node (node (node (node p1327 p1327) p1328) (node (node p1327 p1327) p1328)) (node (node p1327 p1327) p1328)))) p1314) (node (node (node p1277 p1277) (node p1277 p1277)) p1315)) (node (node (node p1327 (node (node (node (node p1327 p1327) p1328) (node (node p1327 p1327) p1328)) (node (node p1327 p1327) p1328))) (node p1327 (node (node (node (node p1327 p1327) p1328) (node (node p1327 p1327) p1328)) (node (node p1327 p1327) p1328)))) p1314)) (node (node p1327 p1327) p1328)]
      rw [op_free hm1629 hm1646 hm1663 hm1680]
      have hn1697 := ref471 p1313 p1314 p1277 p1315 v1
      have hn1698 := ref472 p1313 p1314 p1277 p1315 v1
      have hn1699 := ref473 p1313 p1314 p1277 p1315 v1
      have hn1700 := ref474 p1313 p1314 p1277 p1315 v1
      rw [op_free hn1697 hn1698 hn1699 hn1700]
      have hn1701 := ref475 v1 p1313 p1314 p1277 p1315
      have hn1702 := ref476 v1 p1313 p1314 p1277 p1315
      have hn1703 := ref477 v1 p1313 p1314 p1277 p1315
      have hn1704 := ref478 v1 p1313 p1314 p1277 p1315
      rw [op_free hn1701 hn1702 hn1703 hn1704]
      have hn1705 := ref479 v1 p1313 p1314 p1277 p1315
      have hn1706 := ref480 v1 p1313 p1314 p1277 p1315
      have hn1707 := ref481 v1 p1313 p1314 p1277 p1315
      have hn1708 := ref482 v1 p1313 p1314 p1277 p1315
      rw [op_free hn1705 hn1706 hn1707 hn1708]
      rw [op_c1 v1 (node (node (node (node p1313 p1313) p1314) (node (node (node p1277 p1277) (node p1277 p1277)) p1315)) (node (node p1313 p1313) p1314)) (node v1 p1313)]
    have hn1709 := ref483 p1277 p1278 v0 hm489
    rw [op_free hm1446 hm1535 hm1622 hn1709]
    by_cases hm1710 : c1 v1 (node (node (node p1277 p1277) p1278) v0)
    · obtain ⟨p1329, p1330, p1331, ea1711, eb1712⟩ := c1_elim hm1710
      have e1713 := (ea1711).symm
      subst e1713
      have e1714 := eb1712
      subst e1714
      rw [op_c1 (node (node (node p1277 p1277) p1278) v0) p1330 p1331]
      have hn1715 := ref5 v0 p1330
      have hn1716 := ref6 v0 p1330
      have hn1717 := ref7 v0 p1330
      have hn1718 := ref8 v0 p1330
      rw [op_free hn1715 hn1716 hn1717 hn1718]
      by_cases hm1719 : c1 (node (node (node (node (node p1277 p1277) p1278) v0) (node (node p1330 p1330) p1331)) (node (node (node p1277 p1277) p1278) v0)) (node (node v0 v0) p1330)
      · obtain ⟨p1332, p1333, p1334, ea1720, eb1721⟩ := c1_elim hm1719
        have e1722 := Tr.node.inj ea1720
        have e1723 := Tr.node.inj e1722.1
        have e1724 := e1723.1
        subst e1724
        have e1725 := Tr.node.inj e1723.2
        have e1726 := Tr.node.inj e1725.1
        have e1727 := e1726.1
        subst e1727
        have e1728 := e1725.2
        subst e1728
        have e1729 := Tr.node.inj eb1721
        have e1730 := Tr.node.inj e1729.1
        have e1731 := (e1730.1).symm
        subst e1731
        have e1732 := e1730.2
        subst e1732
        have e1733 := (e1729.2).symm
        subst e1733
        rw [op_c1 (node (node (node p1277 p1277) (node p1277 p1277)) (node p1277 p1277)) (node p1277 p1277) p1331]
        have hn1734 := ref484 p1277 p1331
        have hn1735 := ref485 p1277 p1331
        have hn1736 := ref486 p1277 p1331
        have hn1737 := ref487 p1277 p1331
        rw [op_free hn1734 hn1735 hn1736 hn1737]
        have hn1738 := ref488 p1277 p1331
        have hn1739 := ref489 p1277 p1331
        rw [op_c3 (node p1277 p1277) (node p1277 p1277) (node p1277 p1277) p1331 hn1738 hn1739]
      have hn1740 := ref490 p1277 p1278 v0 p1330 p1331
      have hn1741 := ref491 p1277 p1278 v0 p1330 p1331
      have hn1742 := ref492 p1277 p1278 v0 p1330 p1331
      rw [op_free hm1719 hn1740 hn1741 hn1742]
      have hn1743 := ref493 p1277 p1278 v0 p1330 p1331
      have hn1744 := ref494 p1277 p1278 v0 p1330 p1331
      have hn1745 := ref495 p1277 p1278 v0 p1330 p1331
      have hn1746 := ref496 p1277 p1278 v0 p1330 p1331
      rw [op_free hn1743 hn1744 hn1745 hn1746]
      rw [op_c1 (node (node (node (node (node p1277 p1277) p1278) v0) (node (node p1330 p1330) p1331)) (node (node (node p1277 p1277) p1278) v0)) v0 p1330]
    by_cases hm1747 : c2 v1 (node (node (node p1277 p1277) p1278) v0)
    · obtain ⟨p1335, p1336, p1337, p1338, ea1748, eb1749⟩ := c2_elim hm1747
      have e1750 := (ea1748).symm
      subst e1750
      have e1751 := Tr.node.inj eb1749
      have e1752 := e1751.1
      subst e1752
      have e1753 := (e1751.2).symm
      subst e1753
      rw [op_c2 p1335 (node (node p1277 p1277) p1278) p1337 p1338 hm1710]
      have hn1754 := ref497 p1337 p1335 p1277 p1278 p1338
      have hn1755 := ref498 p1337 p1335 p1277 p1278 p1338
      have hn1756 := ref499 p1337 p1335 p1277 p1278 p1338
      have hn1757 := ref500 p1337 p1335 p1277 p1278 p1338
      rw [op_free hn1754 hn1755 hn1756 hn1757]
      have hn1758 := ref501 p1335 p1277 p1278 p1337 p1338
      have hn1759 := ref502 p1335 p1277 p1278 p1337 p1338
      have hn1760 := ref503 p1335 p1277 p1278 p1337 p1338
      have hn1761 := ref504 p1335 p1277 p1278 p1337 p1338
      rw [op_free hn1758 hn1759 hn1760 hn1761]
      have hn1762 := ref505 p1335 p1277 p1278 p1337 p1338
      have hn1763 := ref506 p1335 p1277 p1278 p1337 p1338
      have hn1764 := ref507 p1335 p1277 p1278 p1337 p1338
      have hn1765 := ref508 p1335 p1277 p1278 p1337 p1338
      rw [op_free hn1762 hn1763 hn1764 hn1765]
      rw [op_c1 (node p1335 (node (node (node p1277 p1277) p1278) (node (node p1337 p1337) (node (node p1335 p1335) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1338))))) (node (node p1337 p1337) (node (node p1335 p1335) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1338))) p1337]
    by_cases hm1766 : c3 v1 (node (node (node p1277 p1277) p1278) v0)
    · obtain ⟨p1339, p1340, p1341, p1342, ea1767, eb1768⟩ := c3_elim hm1766
      have e1769 := (ea1767).symm
      subst e1769
      have e1770 := Tr.node.inj eb1768
      have e1771 := Tr.node.inj e1770.1
      have e1772 := Tr.node.inj e1771.1
      have e1773 := (e1772.1).symm
      subst e1773
      have e1774 := e1772.2
      subst e1774
      have e1775 := (e1771.2).symm
      subst e1775
      have e1776 := (e1770.2).symm
      subst e1776
      rw [op_c3 p1339 p1340 (node p1340 p1340) p1342 hm1710 hm1747]
      have hn1777 := ref509 p1340
      have hn1778 := ref510 p1340
      have hn1779 := ref511 p1340
      have hn1780 := ref512 p1340
      rw [op_free hn1777 hn1778 hn1779 hn1780]
      have hn1781 := ref513 p1339 p1340 p1342
      have hn1782 := ref514 p1339 p1340 p1342
      have hn1783 := ref515 p1339 p1340 p1342
      have hn1784 := ref516 p1339 p1340 p1342
      rw [op_free hn1781 hn1782 hn1783 hn1784]
      have hn1785 := ref517 p1339 p1340 p1342
      have hn1786 := ref518 p1339 p1340 p1342
      have hn1787 := ref519 p1339 p1340 p1342
      have hn1788 := ref520 p1339 p1340 p1342
      rw [op_free hn1785 hn1786 hn1787 hn1788]
      rw [op_c1 (node p1339 (node (node (node (node p1340 p1340) (node p1340 p1340)) (node (node p1339 p1339) p1342)) (node (node p1340 p1340) (node p1340 p1340)))) (node (node p1340 p1340) (node p1340 p1340)) p1340]
    by_cases hm1789 : c4 v1 (node (node (node p1277 p1277) p1278) v0)
    · obtain ⟨p1343, p1344, ea1790, eb1791⟩ := c4_elim hm1789
      have e1792 := (ea1790).symm
      subst e1792
      have e1793 := Tr.node.inj eb1791
      have e1794 := e1793.1
      subst e1794
      have e1795 := (e1793.2).symm
      subst e1795
      rw [op_c4 (node (node p1277 p1277) p1278) p1344 hm1710 hm1747 hm1766]
      have hn1796 := ref521 p1277 p1278 p1344
      have hn1797 := ref522 p1277 p1278 p1344
      have hn1798 := ref523 p1277 p1278 p1344
      have hn1799 := ref524 p1277 p1278 p1344
      rw [op_free hn1796 hn1797 hn1798 hn1799]
      have hn1800 := ref525 p1277 p1278 p1344
      have hn1801 := ref526 p1277 p1278 p1344
      have hn1802 := ref527 p1277 p1278 p1344
      have hn1803 := ref528 p1277 p1278 p1344
      rw [op_free hn1800 hn1801 hn1802 hn1803]
      have hn1804 := ref529 p1277 p1278 p1344
      have hn1805 := ref530 p1277 p1278 p1344
      have hn1806 := ref531 p1277 p1278 p1344
      have hn1807 := ref532 p1277 p1278 p1344
      rw [op_free hn1804 hn1805 hn1806 hn1807]
      rw [op_c1 (node (node (node p1277 p1277) p1278) (node (node (node p1277 p1277) p1278) (node (node (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344)) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344)))) (node (node (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344)) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344)) (node (node (node (node p1277 p1277) p1278) (node (node p1277 p1277) p1278)) p1344)]
    rw [op_free hm1710 hm1747 hm1766 hm1789]
    have hn1808 := ref533 v0 v1 p1277 p1278
    have hn1809 := ref534 v0 v1 p1277 p1278
    have hn1810 := ref535 v0 v1 p1277 p1278
    have hn1811 := ref536 v0 v1 p1277 p1278
    rw [op_free hn1808 hn1809 hn1810 hn1811]
    have hn1812 := ref537 v1 v0 p1277 p1278
    have hn1813 := ref538 v1 v0 p1277 p1278
    have hn1814 := ref539 v1 v0 p1277 p1278
    have hn1815 := ref540 v1 v0 p1277 p1278
    rw [op_free hn1812 hn1813 hn1814 hn1815]
    have hn1816 := ref541 v1 v0 p1277 p1278
    have hn1817 := ref542 v1 v0 p1277 p1278
    have hn1818 := ref543 v1 v0 p1277 p1278
    have hn1819 := ref544 v1 v0 p1277 p1278
    rw [op_free hn1816 hn1817 hn1818 hn1819]
    rw [op_c1 v1 v0 (node v1 (node (node (node p1277 p1277) p1278) v0))]
  rw [op_free hm13 hm489 hm965 hm1441]
  by_cases hm1820 : c1 (node v3 v2) v0
  · obtain ⟨p1345, p1346, p1347, ea1821, eb1822⟩ := c1_elim hm1820
    have e1823 := Tr.node.inj ea1821
    have e1824 := (e1823.1).symm
    subst e1824
    have e1825 := e1823.2
    subst e1825
    have e1826 := eb1822
    subst e1826
    rw [op_c1 v0 p1346 p1347]
    by_cases hm1827 : c1 v1 p1346
    · obtain ⟨p1348, p1349, p1350, ea1828, eb1829⟩ := c1_elim hm1827
      have e1830 := (ea1828).symm
      subst e1830
      have e1831 := eb1829
      subst e1831
      rw [op_c1 p1346 p1349 p1350]
      have hn1832 := ref5 v0 p1349
      have hn1833 := ref6 v0 p1349
      have hn1834 := ref7 v0 p1349
      have hn1835 := ref8 v0 p1349
      rw [op_free hn1832 hn1833 hn1834 hn1835]
      by_cases hm1836 : c1 (node (node p1346 (node (node p1349 p1349) p1350)) p1346) (node (node v0 v0) p1349)
      · obtain ⟨p1351, p1352, p1353, ea1837, eb1838⟩ := c1_elim hm1836
        have e1839 := Tr.node.inj ea1837
        have e1840 := Tr.node.inj e1839.1
        have e1841 := e1840.1
        subst e1841
        have e1842 := Tr.node.inj e1840.2
        have e1843 := Tr.node.inj e1842.1
        have e1844 := e1843.1
        subst e1844
        have e1845 := e1842.2
        subst e1845
        have e1846 := eb1838
        subst e1846
        rw [op_c1 (node (node v0 v0) p1349) p1349 p1350]
        have hn1847 := ref9 p1349 v0 p1350
        have hn1848 := ref10 p1349 v0 p1350
        have hn1849 := ref11 p1349 v0 p1350
        have hn1850 := ref12 p1349 v0 p1350
        rw [op_free hn1847 hn1848 hn1849 hn1850]
        have hn1851 := ref13 p1349 v0 p1350
        have hn1852 := ref14 p1349 v0 p1350
        rw [op_c3 p1349 v0 p1349 p1350 hn1851 hn1852]
      have hn1853 := ref15 p1346 p1349 p1350 v0
      have hn1854 := ref16 p1346 p1349 p1350 v0
      have hn1855 := ref17 p1346 p1349 p1350 v0
      rw [op_free hm1836 hn1853 hn1854 hn1855]
      have hn1856 := ref18 p1346 p1349 p1350 v0
      have hn1857 := ref19 p1346 p1349 p1350 v0
      have hn1858 := ref20 p1346 p1349 p1350 v0
      have hn1859 := ref21 p1346 p1349 p1350 v0
      rw [op_free hn1856 hn1857 hn1858 hn1859]
      rw [op_c1 (node (node p1346 (node (node p1349 p1349) p1350)) p1346) v0 p1349]
    by_cases hm1860 : c2 v1 p1346
    · obtain ⟨p1354, p1355, p1356, p1357, ea1861, eb1862⟩ := c2_elim hm1860
      have e1863 := (ea1861).symm
      subst e1863
      have e1864 := (eb1862).symm
      subst e1864
      rw [op_c2 p1354 p1355 p1356 p1357 hm1827]
      have hn1865 := ref5 v0 p1356
      have hn1866 := ref6 v0 p1356
      have hn1867 := ref7 v0 p1356
      have hn1868 := ref8 v0 p1356
      rw [op_free hn1865 hn1866 hn1867 hn1868]
      have hn1869 := ref22 p1354 p1355 p1356 p1357 v0
      have hn1870 := ref23 p1354 p1355 p1356 p1357 v0
      have hn1871 := ref24 p1354 p1355 p1356 p1357 v0
      have hn1872 := ref25 p1354 p1355 p1356 p1357 v0
      rw [op_free hn1869 hn1870 hn1871 hn1872]
      have hn1873 := ref26 p1354 p1355 p1356 p1357 v0
      have hn1874 := ref27 p1354 p1355 p1356 p1357 v0
      have hn1875 := ref28 p1354 p1355 p1356 p1357 v0
      have hn1876 := ref29 p1354 p1355 p1356 p1357 v0
      rw [op_free hn1873 hn1874 hn1875 hn1876]
      rw [op_c1 (node p1354 (node p1355 (node (node p1356 p1356) (node (node p1354 p1354) (node (node p1355 p1355) p1357))))) v0 p1356]
    by_cases hm1877 : c3 v1 p1346
    · obtain ⟨p1358, p1359, p1360, p1361, ea1878, eb1879⟩ := c3_elim hm1877
      have e1880 := (ea1878).symm
      subst e1880
      have e1881 := (eb1879).symm
      subst e1881
      rw [op_c3 p1358 p1359 p1360 p1361 hm1827 hm1860]
      have hn1882 := ref5 v0 p1359
      have hn1883 := ref6 v0 p1359
      have hn1884 := ref7 v0 p1359
      have hn1885 := ref8 v0 p1359
      rw [op_free hn1882 hn1883 hn1884 hn1885]
      have hn1886 := ref30 p1358 p1359 p1360 p1361 v0
      have hn1887 := ref31 p1358 p1359 p1360 p1361 v0
      have hn1888 := ref32 p1358 p1359 p1360 p1361 v0
      have hn1889 := ref33 p1358 p1359 p1360 p1361 v0
      rw [op_free hn1886 hn1887 hn1888 hn1889]
      have hn1890 := ref34 p1358 p1359 p1360 p1361 v0
      have hn1891 := ref35 p1358 p1359 p1360 p1361 v0
      have hn1892 := ref36 p1358 p1359 p1360 p1361 v0
      have hn1893 := ref37 p1358 p1359 p1360 p1361 v0
      rw [op_free hn1890 hn1891 hn1892 hn1893]
      rw [op_c1 (node p1358 (node (node (node (node p1359 p1359) p1360) (node (node p1358 p1358) p1361)) (node (node p1359 p1359) p1360))) v0 p1359]
    by_cases hm1894 : c4 v1 p1346
    · obtain ⟨p1362, p1363, ea1895, eb1896⟩ := c4_elim hm1894
      have e1897 := (ea1895).symm
      subst e1897
      have e1898 := (eb1896).symm
      subst e1898
      rw [op_c4 p1362 p1363 hm1827 hm1860 hm1877]
      have hn1899 := ref38 v0 p1362 p1363
      have hn1900 := ref39 v0 p1362 p1363
      have hn1901 := ref40 v0 p1362 p1363
      have hn1902 := ref41 v0 p1362 p1363
      rw [op_free hn1899 hn1900 hn1901 hn1902]
      have hn1903 := ref42 p1362 p1363 v0
      have hn1904 := ref43 p1362 p1363 v0
      have hn1905 := ref44 p1362 p1363 v0
      have hn1906 := ref45 p1362 p1363 v0
      rw [op_free hn1903 hn1904 hn1905 hn1906]
      have hn1907 := ref46 p1362 p1363 v0
      have hn1908 := ref47 p1362 p1363 v0
      have hn1909 := ref48 p1362 p1363 v0
      have hn1910 := ref49 p1362 p1363 v0
      rw [op_free hn1907 hn1908 hn1909 hn1910]
      rw [op_c1 (node p1362 (node p1362 (node (node (node (node p1362 p1362) p1363) (node (node p1362 p1362) p1363)) (node (node p1362 p1362) p1363)))) v0 (node (node p1362 p1362) p1363)]
    rw [op_free hm1827 hm1860 hm1877 hm1894]
    have hn1911 := ref50 v0 v1 p1346
    have hn1912 := ref51 v0 v1 p1346
    have hn1913 := ref52 v0 v1 p1346
    have hn1914 := ref53 v0 v1 p1346
    rw [op_free hn1911 hn1912 hn1913 hn1914]
    have hn1915 := ref54 v1 v0 p1346
    have hn1916 := ref55 v1 v0 p1346
    have hn1917 := ref56 v1 v0 p1346
    have hn1918 := ref57 v1 v0 p1346
    rw [op_free hn1915 hn1916 hn1917 hn1918]
    have hn1919 := ref58 v1 v0 p1346
    have hn1920 := ref59 v1 v0 p1346
    have hn1921 := ref60 v1 v0 p1346
    have hn1922 := ref61 v1 v0 p1346
    rw [op_free hn1919 hn1920 hn1921 hn1922]
    rw [op_c1 v1 v0 (node v1 p1346)]
  by_cases hm1923 : c2 (node v3 v2) v0
  · obtain ⟨p1364, p1365, p1366, p1367, ea1924, eb1925⟩ := c2_elim hm1923
    have e1926 := Tr.node.inj ea1924
    have e1927 := e1926.1
    subst e1927
    have e1928 := (e1926.2).symm
    subst e1928
    have e1929 := (eb1925).symm
    subst e1929
    rw [op_c2 v3 p1365 p1366 p1367 hm1820]
    by_cases hm1930 : c1 v1 p1366
    · obtain ⟨p1368, p1369, p1370, ea1931, eb1932⟩ := c1_elim hm1930
      have e1933 := (ea1931).symm
      subst e1933
      have e1934 := eb1932
      subst e1934
      rw [op_c1 p1366 p1369 p1370]
      have hn1935 := ref62 p1365 p1366 v3 p1367 p1369
      have hn1936 := ref63 p1365 p1366 v3 p1367 p1369
      have hn1937 := ref64 p1365 p1366 v3 p1367 p1369
      have hn1938 := ref65 p1365 p1366 v3 p1367 p1369
      rw [op_free hn1935 hn1936 hn1937 hn1938]
      have hn1939 := ref66 p1366 p1369 p1370 p1365 v3 p1367
      have hn1940 := ref67 p1366 p1369 p1370 p1365 v3 p1367
      have hn1941 := ref68 p1366 p1369 p1370 p1365 v3 p1367
      have hn1942 := ref69 p1366 p1369 p1370 p1365 v3 p1367
      rw [op_free hn1939 hn1940 hn1941 hn1942]
      have hn1943 := ref70 p1366 p1369 p1370 p1365 v3 p1367
      have hn1944 := ref71 p1366 p1369 p1370 p1365 v3 p1367
      have hn1945 := ref72 p1366 p1369 p1370 p1365 v3 p1367
      have hn1946 := ref73 p1366 p1369 p1370 p1365 v3 p1367
      rw [op_free hn1943 hn1944 hn1945 hn1946]
      rw [op_c1 (node (node p1366 (node (node p1369 p1369) p1370)) p1366) (node p1365 (node (node p1366 p1366) (node (node v3 v3) (node (node p1365 p1365) p1367)))) p1369]
    by_cases hm1947 : c2 v1 p1366
    · obtain ⟨p1371, p1372, p1373, p1374, ea1948, eb1949⟩ := c2_elim hm1947
      have e1950 := (ea1948).symm
      subst e1950
      have e1951 := (eb1949).symm
      subst e1951
      rw [op_c2 p1371 p1372 p1373 p1374 hm1930]
      have hn1952 := ref74 p1365 p1372 p1373 p1371 p1374 v3 p1367
      have hn1953 := ref75 p1365 p1372 p1373 p1371 p1374 v3 p1367
      have hn1954 := ref76 p1365 p1372 p1373 p1371 p1374 v3 p1367
      have hn1955 := ref77 p1365 p1372 p1373 p1371 p1374 v3 p1367
      rw [op_free hn1952 hn1953 hn1954 hn1955]
      have hn1956 := ref78 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1957 := ref79 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1958 := ref80 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1959 := ref81 p1371 p1372 p1373 p1374 p1365 v3 p1367
      rw [op_free hn1956 hn1957 hn1958 hn1959]
      have hn1960 := ref82 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1961 := ref83 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1962 := ref84 p1371 p1372 p1373 p1374 p1365 v3 p1367
      have hn1963 := ref85 p1371 p1372 p1373 p1374 p1365 v3 p1367
      rw [op_free hn1960 hn1961 hn1962 hn1963]
      rw [op_c1 (node p1371 (node p1372 (node (node p1373 p1373) (node (node p1371 p1371) (node (node p1372 p1372) p1374))))) (node p1365 (node (node (node p1372 (node (node p1373 p1373) (node (node p1371 p1371) (node (node p1372 p1372) p1374)))) (node p1372 (node (node p1373 p1373) (node (node p1371 p1371) (node (node p1372 p1372) p1374))))) (node (node v3 v3) (node (node p1365 p1365) p1367)))) p1373]
    by_cases hm1964 : c3 v1 p1366
    · obtain ⟨p1375, p1376, p1377, p1378, ea1965, eb1966⟩ := c3_elim hm1964
      have e1967 := (ea1965).symm
      subst e1967
      have e1968 := (eb1966).symm
      subst e1968
      rw [op_c3 p1375 p1376 p1377 p1378 hm1930 hm1947]
      have hn1969 := ref86 p1365 p1376 p1377 p1375 p1378 v3 p1367
      have hn1970 := ref87 p1365 p1376 p1377 p1375 p1378 v3 p1367
      have hn1971 := ref88 p1365 p1376 p1377 p1375 p1378 v3 p1367
      have hn1972 := ref89 p1365 p1376 p1377 p1375 p1378 v3 p1367
      rw [op_free hn1969 hn1970 hn1971 hn1972]
      have hn1973 := ref90 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1974 := ref91 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1975 := ref92 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1976 := ref93 p1375 p1376 p1377 p1378 p1365 v3 p1367
      rw [op_free hn1973 hn1974 hn1975 hn1976]
      have hn1977 := ref94 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1978 := ref95 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1979 := ref96 p1375 p1376 p1377 p1378 p1365 v3 p1367
      have hn1980 := ref97 p1375 p1376 p1377 p1378 p1365 v3 p1367
      rw [op_free hn1977 hn1978 hn1979 hn1980]
      rw [op_c1 (node p1375 (node (node (node (node p1376 p1376) p1377) (node (node p1375 p1375) p1378)) (node (node p1376 p1376) p1377))) (node p1365 (node (node (node (node (node (node p1376 p1376) p1377) (node (node p1375 p1375) p1378)) (node (node p1376 p1376) p1377)) (node (node (node (node p1376 p1376) p1377) (node (node p1375 p1375) p1378)) (node (node p1376 p1376) p1377))) (node (node v3 v3) (node (node p1365 p1365) p1367)))) p1376]
    by_cases hm1981 : c4 v1 p1366
    · obtain ⟨p1379, p1380, ea1982, eb1983⟩ := c4_elim hm1981
      have e1984 := (ea1982).symm
      subst e1984
      have e1985 := (eb1983).symm
      subst e1985
      rw [op_c4 p1379 p1380 hm1930 hm1947 hm1964]
      have hn1986 := ref98 p1365 p1379 p1380 v3 p1367
      have hn1987 := ref99 p1365 p1379 p1380 v3 p1367
      have hn1988 := ref100 p1365 p1379 p1380 v3 p1367
      have hn1989 := ref101 p1365 p1379 p1380 v3 p1367
      rw [op_free hn1986 hn1987 hn1988 hn1989]
      have hn1990 := ref102 p1379 p1380 p1365 v3 p1367
      have hn1991 := ref103 p1379 p1380 p1365 v3 p1367
      have hn1992 := ref104 p1379 p1380 p1365 v3 p1367
      have hn1993 := ref105 p1379 p1380 p1365 v3 p1367
      rw [op_free hn1990 hn1991 hn1992 hn1993]
      have hn1994 := ref106 p1379 p1380 p1365 v3 p1367
      have hn1995 := ref107 p1379 p1380 p1365 v3 p1367
      have hn1996 := ref108 p1379 p1380 p1365 v3 p1367
      have hn1997 := ref109 p1379 p1380 p1365 v3 p1367
      rw [op_free hn1994 hn1995 hn1996 hn1997]
      rw [op_c1 (node p1379 (node p1379 (node (node (node (node p1379 p1379) p1380) (node (node p1379 p1379) p1380)) (node (node p1379 p1379) p1380)))) (node p1365 (node (node (node p1379 (node (node (node (node p1379 p1379) p1380) (node (node p1379 p1379) p1380)) (node (node p1379 p1379) p1380))) (node p1379 (node (node (node (node p1379 p1379) p1380) (node (node p1379 p1379) p1380)) (node (node p1379 p1379) p1380)))) (node (node v3 v3) (node (node p1365 p1365) p1367)))) (node (node p1379 p1379) p1380)]
    rw [op_free hm1930 hm1947 hm1964 hm1981]
    have hn1998 := ref110 p1365 p1366 v3 p1367 v1
    have hn1999 := ref111 p1365 p1366 v3 p1367 v1
    have hn2000 := ref112 p1365 p1366 v3 p1367 v1
    have hn2001 := ref113 p1365 p1366 v3 p1367 v1
    rw [op_free hn1998 hn1999 hn2000 hn2001]
    have hn2002 := ref114 v1 p1365 p1366 v3 p1367
    have hn2003 := ref115 v1 p1365 p1366 v3 p1367
    have hn2004 := ref116 v1 p1365 p1366 v3 p1367
    have hn2005 := ref117 v1 p1365 p1366 v3 p1367
    rw [op_free hn2002 hn2003 hn2004 hn2005]
    have hn2006 := ref118 v1 p1365 p1366 v3 p1367
    have hn2007 := ref119 v1 p1365 p1366 v3 p1367
    have hn2008 := ref120 v1 p1365 p1366 v3 p1367
    have hn2009 := ref121 v1 p1365 p1366 v3 p1367
    rw [op_free hn2006 hn2007 hn2008 hn2009]
    rw [op_c1 v1 (node p1365 (node (node p1366 p1366) (node (node v3 v3) (node (node p1365 p1365) p1367)))) (node v1 p1366)]
  by_cases hm2010 : c3 (node v3 v2) v0
  · obtain ⟨p1381, p1382, p1383, p1384, ea2011, eb2012⟩ := c3_elim hm2010
    have e2013 := Tr.node.inj ea2011
    have e2014 := e2013.1
    subst e2014
    have e2015 := (e2013.2).symm
    subst e2015
    have e2016 := (eb2012).symm
    subst e2016
    rw [op_c3 v3 p1382 p1383 p1384 hm1820 hm1923]
    by_cases hm2017 : c1 v1 p1382
    · obtain ⟨p1385, p1386, p1387, ea2018, eb2019⟩ := c1_elim hm2017
      have e2020 := (ea2018).symm
      subst e2020
      have e2021 := eb2019
      subst e2021
      rw [op_c1 p1382 p1386 p1387]
      have hn2022 := ref122 p1382 p1383 v3 p1384 p1386
      have hn2023 := ref123 p1382 p1383 v3 p1384 p1386
      have hn2024 := ref124 p1382 p1383 v3 p1384 p1386
      have hn2025 := ref125 p1382 p1383 v3 p1384 p1386
      rw [op_free hn2022 hn2023 hn2024 hn2025]
      have hn2026 := ref126 p1382 p1386 p1387 p1383 v3 p1384
      have hn2027 := ref127 p1382 p1386 p1387 p1383 v3 p1384
      have hn2028 := ref128 p1382 p1386 p1387 p1383 v3 p1384
      have hn2029 := ref129 p1382 p1386 p1387 p1383 v3 p1384
      rw [op_free hn2026 hn2027 hn2028 hn2029]
      have hn2030 := ref130 p1382 p1386 p1387 p1383 v3 p1384
      have hn2031 := ref131 p1382 p1386 p1387 p1383 v3 p1384
      have hn2032 := ref132 p1382 p1386 p1387 p1383 v3 p1384
      have hn2033 := ref133 p1382 p1386 p1387 p1383 v3 p1384
      rw [op_free hn2030 hn2031 hn2032 hn2033]
      rw [op_c1 (node (node p1382 (node (node p1386 p1386) p1387)) p1382) (node (node (node (node p1382 p1382) p1383) (node (node v3 v3) p1384)) (node (node p1382 p1382) p1383)) p1386]
    by_cases hm2034 : c2 v1 p1382
    · obtain ⟨p1388, p1389, p1390, p1391, ea2035, eb2036⟩ := c2_elim hm2034
      have e2037 := (ea2035).symm
      subst e2037
      have e2038 := (eb2036).symm
      subst e2038
      rw [op_c2 p1388 p1389 p1390 p1391 hm2017]
      have hn2039 := ref134 p1389 p1390 p1388 p1391 p1383 v3 p1384
      have hn2040 := ref135 p1389 p1390 p1388 p1391 p1383 v3 p1384
      have hn2041 := ref136 p1389 p1390 p1388 p1391 p1383 v3 p1384
      have hn2042 := ref137 p1389 p1390 p1388 p1391 p1383 v3 p1384
      rw [op_free hn2039 hn2040 hn2041 hn2042]
      have hn2043 := ref138 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2044 := ref139 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2045 := ref140 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2046 := ref141 p1388 p1389 p1390 p1391 p1383 v3 p1384
      rw [op_free hn2043 hn2044 hn2045 hn2046]
      have hn2047 := ref142 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2048 := ref143 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2049 := ref144 p1388 p1389 p1390 p1391 p1383 v3 p1384
      have hn2050 := ref145 p1388 p1389 p1390 p1391 p1383 v3 p1384
      rw [op_free hn2047 hn2048 hn2049 hn2050]
      rw [op_c1 (node p1388 (node p1389 (node (node p1390 p1390) (node (node p1388 p1388) (node (node p1389 p1389) p1391))))) (node (node (node (node (node p1389 (node (node p1390 p1390) (node (node p1388 p1388) (node (node p1389 p1389) p1391)))) (node p1389 (node (node p1390 p1390) (node (node p1388 p1388) (node (node p1389 p1389) p1391))))) p1383) (node (node v3 v3) p1384)) (node (node (node p1389 (node (node p1390 p1390) (node (node p1388 p1388) (node (node p1389 p1389) p1391)))) (node p1389 (node (node p1390 p1390) (node (node p1388 p1388) (node (node p1389 p1389) p1391))))) p1383)) p1390]
    by_cases hm2051 : c3 v1 p1382
    · obtain ⟨p1392, p1393, p1394, p1395, ea2052, eb2053⟩ := c3_elim hm2051
      have e2054 := (ea2052).symm
      subst e2054
      have e2055 := (eb2053).symm
      subst e2055
      rw [op_c3 p1392 p1393 p1394 p1395 hm2017 hm2034]
      have hn2056 := ref146 p1393 p1394 p1392 p1395 p1383 v3 p1384
      have hn2057 := ref147 p1393 p1394 p1392 p1395 p1383 v3 p1384
      have hn2058 := ref148 p1393 p1394 p1392 p1395 p1383 v3 p1384
      have hn2059 := ref149 p1393 p1394 p1392 p1395 p1383 v3 p1384
      rw [op_free hn2056 hn2057 hn2058 hn2059]
      have hn2060 := ref150 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2061 := ref151 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2062 := ref152 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2063 := ref153 p1392 p1393 p1394 p1395 p1383 v3 p1384
      rw [op_free hn2060 hn2061 hn2062 hn2063]
      have hn2064 := ref154 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2065 := ref155 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2066 := ref156 p1392 p1393 p1394 p1395 p1383 v3 p1384
      have hn2067 := ref157 p1392 p1393 p1394 p1395 p1383 v3 p1384
      rw [op_free hn2064 hn2065 hn2066 hn2067]
      rw [op_c1 (node p1392 (node (node (node (node p1393 p1393) p1394) (node (node p1392 p1392) p1395)) (node (node p1393 p1393) p1394))) (node (node (node (node (node (node (node (node p1393 p1393) p1394) (node (node p1392 p1392) p1395)) (node (node p1393 p1393) p1394)) (node (node (node (node p1393 p1393) p1394) (node (node p1392 p1392) p1395)) (node (node p1393 p1393) p1394))) p1383) (node (node v3 v3) p1384)) (node (node (node (node (node (node p1393 p1393) p1394) (node (node p1392 p1392) p1395)) (node (node p1393 p1393) p1394)) (node (node (node (node p1393 p1393) p1394) (node (node p1392 p1392) p1395)) (node (node p1393 p1393) p1394))) p1383)) p1393]
    by_cases hm2068 : c4 v1 p1382
    · obtain ⟨p1396, p1397, ea2069, eb2070⟩ := c4_elim hm2068
      have e2071 := (ea2069).symm
      subst e2071
      have e2072 := (eb2070).symm
      subst e2072
      rw [op_c4 p1396 p1397 hm2017 hm2034 hm2051]
      have hn2073 := ref158 p1396 p1397 p1383 v3 p1384
      have hn2074 := ref159 p1396 p1397 p1383 v3 p1384
      have hn2075 := ref160 p1396 p1397 p1383 v3 p1384
      have hn2076 := ref161 p1396 p1397 p1383 v3 p1384
      rw [op_free hn2073 hn2074 hn2075 hn2076]
      have hn2077 := ref162 p1396 p1397 p1383 v3 p1384
      have hn2078 := ref163 p1396 p1397 p1383 v3 p1384
      have hn2079 := ref164 p1396 p1397 p1383 v3 p1384
      have hn2080 := ref165 p1396 p1397 p1383 v3 p1384
      rw [op_free hn2077 hn2078 hn2079 hn2080]
      have hn2081 := ref166 p1396 p1397 p1383 v3 p1384
      have hn2082 := ref167 p1396 p1397 p1383 v3 p1384
      have hn2083 := ref168 p1396 p1397 p1383 v3 p1384
      have hn2084 := ref169 p1396 p1397 p1383 v3 p1384
      rw [op_free hn2081 hn2082 hn2083 hn2084]
      rw [op_c1 (node p1396 (node p1396 (node (node (node (node p1396 p1396) p1397) (node (node p1396 p1396) p1397)) (node (node p1396 p1396) p1397)))) (node (node (node (node (node p1396 (node (node (node (node p1396 p1396) p1397) (node (node p1396 p1396) p1397)) (node (node p1396 p1396) p1397))) (node p1396 (node (node (node (node p1396 p1396) p1397) (node (node p1396 p1396) p1397)) (node (node p1396 p1396) p1397)))) p1383) (node (node v3 v3) p1384)) (node (node (node p1396 (node (node (node (node p1396 p1396) p1397) (node (node p1396 p1396) p1397)) (node (node p1396 p1396) p1397))) (node p1396 (node (node (node (node p1396 p1396) p1397) (node (node p1396 p1396) p1397)) (node (node p1396 p1396) p1397)))) p1383)) (node (node p1396 p1396) p1397)]
    rw [op_free hm2017 hm2034 hm2051 hm2068]
    have hn2085 := ref170 p1382 p1383 v3 p1384 v1
    have hn2086 := ref171 p1382 p1383 v3 p1384 v1
    have hn2087 := ref172 p1382 p1383 v3 p1384 v1
    have hn2088 := ref173 p1382 p1383 v3 p1384 v1
    rw [op_free hn2085 hn2086 hn2087 hn2088]
    have hn2089 := ref174 v1 p1382 p1383 v3 p1384
    have hn2090 := ref175 v1 p1382 p1383 v3 p1384
    have hn2091 := ref176 v1 p1382 p1383 v3 p1384
    have hn2092 := ref177 v1 p1382 p1383 v3 p1384
    rw [op_free hn2089 hn2090 hn2091 hn2092]
    have hn2093 := ref178 v1 p1382 p1383 v3 p1384
    have hn2094 := ref179 v1 p1382 p1383 v3 p1384
    have hn2095 := ref180 v1 p1382 p1383 v3 p1384
    have hn2096 := ref181 v1 p1382 p1383 v3 p1384
    rw [op_free hn2093 hn2094 hn2095 hn2096]
    rw [op_c1 v1 (node (node (node (node p1382 p1382) p1383) (node (node v3 v3) p1384)) (node (node p1382 p1382) p1383)) (node v1 p1382)]
  by_cases hm2097 : c4 (node v3 v2) v0
  · obtain ⟨p1398, p1399, ea2098, eb2099⟩ := c4_elim hm2097
    have e2100 := Tr.node.inj ea2098
    have e2101 := e2100.1
    subst e2101
    have e2102 := (e2100.2).symm
    subst e2102
    have e2103 := (eb2099).symm
    subst e2103
    rw [op_c4 v3 p1399 hm1820 hm1923 hm2010]
    by_cases hm2104 : c1 v1 (node (node v3 v3) p1399)
    · obtain ⟨p1400, p1401, p1402, ea2105, eb2106⟩ := c1_elim hm2104
      have e2107 := (ea2105).symm
      subst e2107
      have e2108 := eb2106
      subst e2108
      rw [op_c1 (node (node v3 v3) p1399) p1401 p1402]
      have hn2109 := ref182 v3 p1399 p1401
      have hn2110 := ref183 v3 p1399 p1401
      have hn2111 := ref184 v3 p1399 p1401
      have hn2112 := ref185 v3 p1399 p1401
      rw [op_free hn2109 hn2110 hn2111 hn2112]
      have hn2113 := ref186 v3 p1399 p1401 p1402
      have hn2114 := ref187 v3 p1399 p1401 p1402
      have hn2115 := ref188 v3 p1399 p1401 p1402
      have hn2116 := ref189 v3 p1399 p1401 p1402
      rw [op_free hn2113 hn2114 hn2115 hn2116]
      have hn2117 := ref190 v3 p1399 p1401 p1402
      have hn2118 := ref191 v3 p1399 p1401 p1402
      have hn2119 := ref192 v3 p1399 p1401 p1402
      have hn2120 := ref193 v3 p1399 p1401 p1402
      rw [op_free hn2117 hn2118 hn2119 hn2120]
      rw [op_c1 (node (node (node (node v3 v3) p1399) (node (node p1401 p1401) p1402)) (node (node v3 v3) p1399)) (node v3 (node (node (node (node v3 v3) p1399) (node (node v3 v3) p1399)) (node (node v3 v3) p1399))) p1401]
    by_cases hm2121 : c2 v1 (node (node v3 v3) p1399)
    · obtain ⟨p1403, p1404, p1405, p1406, ea2122, eb2123⟩ := c2_elim hm2121
      have e2124 := (ea2122).symm
      subst e2124
      have e2125 := Tr.node.inj eb2123
      have e2126 := e2125.1
      subst e2126
      have e2127 := (e2125.2).symm
      subst e2127
      rw [op_c2 p1403 (node v3 v3) p1405 p1406 hm2104]
      have hn2128 := ref194 v3 p1405 p1403 p1406
      have hn2129 := ref195 v3 p1405 p1403 p1406
      have hn2130 := ref196 v3 p1405 p1403 p1406
      have hn2131 := ref197 v3 p1405 p1403 p1406
      rw [op_free hn2128 hn2129 hn2130 hn2131]
      have hn2132 := ref198 p1403 v3 p1405 p1406
      have hn2133 := ref199 p1403 v3 p1405 p1406
      have hn2134 := ref200 p1403 v3 p1405 p1406
      have hn2135 := ref201 p1403 v3 p1405 p1406
      rw [op_free hn2132 hn2133 hn2134 hn2135]
      have hn2136 := ref202 p1403 v3 p1405 p1406
      have hn2137 := ref203 p1403 v3 p1405 p1406
      have hn2138 := ref204 p1403 v3 p1405 p1406
      have hn2139 := ref205 p1403 v3 p1405 p1406
      rw [op_free hn2136 hn2137 hn2138 hn2139]
      rw [op_c1 (node p1403 (node (node v3 v3) (node (node p1405 p1405) (node (node p1403 p1403) (node (node (node v3 v3) (node v3 v3)) p1406))))) (node v3 (node (node (node (node v3 v3) (node (node p1405 p1405) (node (node p1403 p1403) (node (node (node v3 v3) (node v3 v3)) p1406)))) (node (node v3 v3) (node (node p1405 p1405) (node (node p1403 p1403) (node (node (node v3 v3) (node v3 v3)) p1406))))) (node (node v3 v3) (node (node p1405 p1405) (node (node p1403 p1403) (node (node (node v3 v3) (node v3 v3)) p1406)))))) p1405]
    by_cases hm2140 : c3 v1 (node (node v3 v3) p1399)
    · obtain ⟨p1407, p1408, p1409, p1410, ea2141, eb2142⟩ := c3_elim hm2140
      have e2143 := (ea2141).symm
      subst e2143
      have e2144 := Tr.node.inj eb2142
      have e2145 := Tr.node.inj e2144.1
      have e2146 := (e2145.1).symm
      subst e2146
      have e2147 := Tr.node.inj e2145.2
      have e2148 := Tr.node.inj e2147.1
      have e2149 := (e2148.1).symm
      subst e2149
      have e2150 := e2147.2
      subst e2150
      have e2151 := (e2144.2).symm
      subst e2151
      rw [op_c3 p1407 p1407 p1409 p1409 hm2104 hm2121]
      have hn2152 := ref206 p1407 p1409
      have hn2153 := ref207 p1407 p1409
      have hn2154 := ref208 p1407 p1409
      have hn2155 := ref209 p1407 p1409
      rw [op_free hn2152 hn2153 hn2154 hn2155]
      have hn2156 := ref210 p1407 p1409
      have hn2157 := ref211 p1407 p1409
      have hn2158 := ref212 p1407 p1409
      have hn2159 := ref213 p1407 p1409
      rw [op_free hn2156 hn2157 hn2158 hn2159]
      have hn2160 := ref214 p1407 p1409
      have hn2161 := ref215 p1407 p1409
      have hn2162 := ref216 p1407 p1409
      have hn2163 := ref217 p1407 p1409
      rw [op_free hn2160 hn2161 hn2162 hn2163]
      rw [op_c1 (node p1407 (node (node (node (node p1407 p1407) p1409) (node (node p1407 p1407) p1409)) (node (node p1407 p1407) p1409))) (node (node (node p1407 p1407) p1409) (node (node (node (node (node (node p1407 p1407) p1409) (node (node p1407 p1407) p1409)) (node (node p1407 p1407) p1409)) (node (node (node (node p1407 p1407) p1409) (node (node p1407 p1407) p1409)) (node (node p1407 p1407) p1409))) (node (node (node (node p1407 p1407) p1409) (node (node p1407 p1407) p1409)) (node (node p1407 p1407) p1409)))) p1407]
    by_cases hm2164 : c4 v1 (node (node v3 v3) p1399)
    · obtain ⟨p1411, p1412, ea2165, eb2166⟩ := c4_elim hm2164
      have e2167 := (ea2165).symm
      subst e2167
      have e2168 := Tr.node.inj eb2166
      have e2169 := e2168.1
      subst e2169
      have e2170 := (e2168.2).symm
      subst e2170
      rw [op_c4 (node v3 v3) p1412 hm2104 hm2121 hm2140]
      have hn2171 := ref218 v3 p1412
      have hn2172 := ref219 v3 p1412
      have hn2173 := ref220 v3 p1412
      have hn2174 := ref221 v3 p1412
      rw [op_free hn2171 hn2172 hn2173 hn2174]
      have hn2175 := ref222 v3 p1412
      have hn2176 := ref223 v3 p1412
      have hn2177 := ref224 v3 p1412
      have hn2178 := ref225 v3 p1412
      rw [op_free hn2175 hn2176 hn2177 hn2178]
      have hn2179 := ref226 v3 p1412
      have hn2180 := ref227 v3 p1412
      have hn2181 := ref228 v3 p1412
      have hn2182 := ref229 v3 p1412
      rw [op_free hn2179 hn2180 hn2181 hn2182]
      rw [op_c1 (node (node v3 v3) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) p1412) (node (node (node v3 v3) (node v3 v3)) p1412)) (node (node (node v3 v3) (node v3 v3)) p1412)))) (node v3 (node (node (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) p1412) (node (node (node v3 v3) (node v3 v3)) p1412)) (node (node (node v3 v3) (node v3 v3)) p1412))) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) p1412) (node (node (node v3 v3) (node v3 v3)) p1412)) (node (node (node v3 v3) (node v3 v3)) p1412)))) (node (node v3 v3) (node (node (node (node (node v3 v3) (node v3 v3)) p1412) (node (node (node v3 v3) (node v3 v3)) p1412)) (node (node (node v3 v3) (node v3 v3)) p1412))))) (node (node (node v3 v3) (node v3 v3)) p1412)]
    rw [op_free hm2104 hm2121 hm2140 hm2164]
    have hn2183 := ref230 v3 p1399 v1
    have hn2184 := ref231 v3 p1399 v1
    have hn2185 := ref232 v3 p1399 v1
    have hn2186 := ref233 v3 p1399 v1
    rw [op_free hn2183 hn2184 hn2185 hn2186]
    have hn2187 := ref234 v1 v3 p1399
    have hn2188 := ref235 v1 v3 p1399
    have hn2189 := ref236 v1 v3 p1399
    have hn2190 := ref237 v1 v3 p1399
    rw [op_free hn2187 hn2188 hn2189 hn2190]
    have hn2191 := ref238 v1 v3 p1399
    have hn2192 := ref239 v1 v3 p1399
    have hn2193 := ref240 v1 v3 p1399
    have hn2194 := ref241 v1 v3 p1399
    rw [op_free hn2191 hn2192 hn2193 hn2194]
    rw [op_c1 v1 (node v3 (node (node (node (node v3 v3) p1399) (node (node v3 v3) p1399)) (node (node v3 v3) p1399))) (node v1 (node (node v3 v3) p1399))]
  rw [op_free hm1820 hm1923 hm2010 hm2097]
  by_cases hm2195 : c1 v1 (node (node v3 v2) v0)
  · obtain ⟨p1413, p1414, p1415, ea2196, eb2197⟩ := c1_elim hm2195
    have e2198 := (ea2196).symm
    subst e2198
    have e2199 := eb2197
    subst e2199
    rw [op_c1 (node (node v3 v2) v0) p1414 p1415]
    have hn2200 := ref5 v0 p1414
    have hn2201 := ref6 v0 p1414
    have hn2202 := ref7 v0 p1414
    have hn2203 := ref8 v0 p1414
    rw [op_free hn2200 hn2201 hn2202 hn2203]
    by_cases hm2204 : c1 (node (node (node (node v3 v2) v0) (node (node p1414 p1414) p1415)) (node (node v3 v2) v0)) (node (node v0 v0) p1414)
    · obtain ⟨p1416, p1417, p1418, ea2205, eb2206⟩ := c1_elim hm2204
      have e2207 := Tr.node.inj ea2205
      have e2208 := Tr.node.inj e2207.1
      have e2209 := e2208.1
      subst e2209
      have e2210 := Tr.node.inj e2208.2
      have e2211 := Tr.node.inj e2210.1
      have e2212 := e2211.1
      subst e2212
      have e2213 := e2210.2
      subst e2213
      have e2214 := Tr.node.inj eb2206
      have e2215 := Tr.node.inj e2214.1
      have e2216 := e2215.1
      subst e2216
      have e2217 := e2215.2
      subst e2217
      have e2218 := (e2214.2).symm
      subst e2218
      rw [op_c1 (node (node v0 v0) v0) v0 p1415]
      have hn2219 := ref242 v0 p1415
      have hn2220 := ref243 v0 p1415
      have hn2221 := ref244 v0 p1415
      have hn2222 := ref245 v0 p1415
      rw [op_free hn2219 hn2220 hn2221 hn2222]
      have hn2223 := ref246 v0 p1415
      have hn2224 := ref247 v0 p1415
      rw [op_c3 v0 v0 v0 p1415 hn2223 hn2224]
    have hn2225 := ref545 v3 v2 v0 p1414 p1415
    have hn2226 := ref546 v3 v2 v0 p1414 p1415
    have hn2227 := ref547 v3 v2 v0 p1414 p1415
    rw [op_free hm2204 hn2225 hn2226 hn2227]
    have hn2228 := ref548 v3 v2 v0 p1414 p1415
    have hn2229 := ref549 v3 v2 v0 p1414 p1415
    have hn2230 := ref550 v3 v2 v0 p1414 p1415
    have hn2231 := ref551 v3 v2 v0 p1414 p1415
    rw [op_free hn2228 hn2229 hn2230 hn2231]
    rw [op_c1 (node (node (node (node v3 v2) v0) (node (node p1414 p1414) p1415)) (node (node v3 v2) v0)) v0 p1414]
  by_cases hm2232 : c2 v1 (node (node v3 v2) v0)
  · obtain ⟨p1419, p1420, p1421, p1422, ea2233, eb2234⟩ := c2_elim hm2232
    have e2235 := (ea2233).symm
    subst e2235
    have e2236 := Tr.node.inj eb2234
    have e2237 := e2236.1
    subst e2237
    have e2238 := (e2236.2).symm
    subst e2238
    rw [op_c2 p1419 (node v3 v2) p1421 p1422 hm2195]
    have hn2239 := ref552 p1421 p1419 v3 v2 p1422
    have hn2240 := ref553 p1421 p1419 v3 v2 p1422
    have hn2241 := ref554 p1421 p1419 v3 v2 p1422
    have hn2242 := ref555 p1421 p1419 v3 v2 p1422
    rw [op_free hn2239 hn2240 hn2241 hn2242]
    have hn2243 := ref556 p1419 v3 v2 p1421 p1422
    have hn2244 := ref557 p1419 v3 v2 p1421 p1422
    have hn2245 := ref558 p1419 v3 v2 p1421 p1422
    have hn2246 := ref559 p1419 v3 v2 p1421 p1422
    rw [op_free hn2243 hn2244 hn2245 hn2246]
    have hn2247 := ref560 p1419 v3 v2 p1421 p1422
    have hn2248 := ref561 p1419 v3 v2 p1421 p1422
    have hn2249 := ref562 p1419 v3 v2 p1421 p1422
    have hn2250 := ref563 p1419 v3 v2 p1421 p1422
    rw [op_free hn2247 hn2248 hn2249 hn2250]
    rw [op_c1 (node p1419 (node (node v3 v2) (node (node p1421 p1421) (node (node p1419 p1419) (node (node (node v3 v2) (node v3 v2)) p1422))))) (node (node p1421 p1421) (node (node p1419 p1419) (node (node (node v3 v2) (node v3 v2)) p1422))) p1421]
  by_cases hm2251 : c3 v1 (node (node v3 v2) v0)
  · obtain ⟨p1423, p1424, p1425, p1426, ea2252, eb2253⟩ := c3_elim hm2251
    have e2254 := (ea2252).symm
    subst e2254
    have e2255 := Tr.node.inj eb2253
    have e2256 := Tr.node.inj e2255.1
    have e2257 := (e2256.1).symm
    subst e2257
    have e2258 := (e2256.2).symm
    subst e2258
    have e2259 := (e2255.2).symm
    subst e2259
    rw [op_c3 p1423 p1424 p1425 p1426 hm2195 hm2232]
    have hn2260 := ref267 p1424 p1425
    have hn2261 := ref268 p1424 p1425
    have hn2262 := ref269 p1424 p1425
    have hn2263 := ref270 p1424 p1425
    rw [op_free hn2260 hn2261 hn2262 hn2263]
    have hn2264 := ref271 p1423 p1424 p1425 p1426
    have hn2265 := ref272 p1423 p1424 p1425 p1426
    have hn2266 := ref273 p1423 p1424 p1425 p1426
    have hn2267 := ref274 p1423 p1424 p1425 p1426
    rw [op_free hn2264 hn2265 hn2266 hn2267]
    have hn2268 := ref275 p1423 p1424 p1425 p1426
    have hn2269 := ref276 p1423 p1424 p1425 p1426
    have hn2270 := ref277 p1423 p1424 p1425 p1426
    have hn2271 := ref278 p1423 p1424 p1425 p1426
    rw [op_free hn2268 hn2269 hn2270 hn2271]
    rw [op_c1 (node p1423 (node (node (node (node p1424 p1424) p1425) (node (node p1423 p1423) p1426)) (node (node p1424 p1424) p1425))) (node (node p1424 p1424) p1425) p1424]
  by_cases hm2272 : c4 v1 (node (node v3 v2) v0)
  · obtain ⟨p1427, p1428, ea2273, eb2274⟩ := c4_elim hm2272
    have e2275 := (ea2273).symm
    subst e2275
    have e2276 := Tr.node.inj eb2274
    have e2277 := e2276.1
    subst e2277
    have e2278 := (e2276.2).symm
    subst e2278
    rw [op_c4 (node v3 v2) p1428 hm2195 hm2232 hm2251]
    have hn2279 := ref564 v3 v2 p1428
    have hn2280 := ref565 v3 v2 p1428
    have hn2281 := ref566 v3 v2 p1428
    have hn2282 := ref567 v3 v2 p1428
    rw [op_free hn2279 hn2280 hn2281 hn2282]
    have hn2283 := ref568 v3 v2 p1428
    have hn2284 := ref569 v3 v2 p1428
    have hn2285 := ref570 v3 v2 p1428
    have hn2286 := ref571 v3 v2 p1428
    rw [op_free hn2283 hn2284 hn2285 hn2286]
    have hn2287 := ref572 v3 v2 p1428
    have hn2288 := ref573 v3 v2 p1428
    have hn2289 := ref574 v3 v2 p1428
    have hn2290 := ref575 v3 v2 p1428
    rw [op_free hn2287 hn2288 hn2289 hn2290]
    rw [op_c1 (node (node v3 v2) (node (node v3 v2) (node (node (node (node (node v3 v2) (node v3 v2)) p1428) (node (node (node v3 v2) (node v3 v2)) p1428)) (node (node (node v3 v2) (node v3 v2)) p1428)))) (node (node (node (node (node v3 v2) (node v3 v2)) p1428) (node (node (node v3 v2) (node v3 v2)) p1428)) (node (node (node v3 v2) (node v3 v2)) p1428)) (node (node (node v3 v2) (node v3 v2)) p1428)]
  rw [op_free hm2195 hm2232 hm2251 hm2272]
  have hn2291 := ref576 v0 v1 v3 v2
  have hn2292 := ref577 v0 v1 v3 v2
  have hn2293 := ref578 v0 v1 v3 v2
  have hn2294 := ref579 v0 v1 v3 v2
  rw [op_free hn2291 hn2292 hn2293 hn2294]
  have hn2295 := ref580 v1 v0 v3 v2
  have hn2296 := ref581 v1 v0 v3 v2
  have hn2297 := ref582 v1 v0 v3 v2
  have hn2298 := ref583 v1 v0 v3 v2
  rw [op_free hn2295 hn2296 hn2297 hn2298]
  have hn2299 := ref584 v1 v0 v3 v2
  have hn2300 := ref585 v1 v0 v3 v2
  have hn2301 := ref586 v1 v0 v3 v2
  have hn2302 := ref587 v1 v0 v3 v2
  rw [op_free hn2299 hn2300 hn2301 hn2302]
  rw [op_c1 v1 v0 (node v1 (node (node v3 v2) v0))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v1 (mop (mop v3 v2) v0)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*((((x*(z*w))*y)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f v1 (f (f (f (f v0 (f v2 v3)) v1) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A64b428a160

#print axioms MDLab.TM10.A64b428a160.model
