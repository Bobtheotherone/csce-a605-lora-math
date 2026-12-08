/-!
# A term model for  x = y*(y*((((x*(y*z))*y)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Af7284fbb38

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

theorem ref303 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref304 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref305 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2 := by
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
  have e8 := e6.2
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj e3.2
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e14.2
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref306 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref307 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node (node (node (node v0 (node (node v2 v2) v3)) v0) (node (node v0 (node (node v2 v2) v3)) v0)) (node (node v4 v4) (node (node v1 v1) v5)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref308 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node (node (node (node v0 (node (node v2 v2) v3)) v0) (node (node v0 (node (node v2 v2) v3)) v0)) (node (node v4 v4) (node (node v1 v1) v5)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref309 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node (node (node (node v0 (node (node v2 v2) v3)) v0) (node (node v0 (node (node v2 v2) v3)) v0)) (node (node v4 v4) (node (node v1 v1) v5)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref310 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node (node (node (node v0 (node (node v2 v2) v3)) v0) (node (node v0 (node (node v2 v2) v3)) v0)) (node (node v4 v4) (node (node v1 v1) v5)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref311 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref312 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2)) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref313 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2)) := by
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
  have e8 := e6.2
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj e3.2
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e14.2
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref314 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2)) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref315 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2))) (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref316 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2))) (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref317 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2))) (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref318 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) (node (node v1 v1) (node (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) v2))) (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node (node v4 v4) (node (node v0 v0) v5)))) := by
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

theorem ref319 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref320 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref321 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3 := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := e15.1
  subst e16
  have e17 := (e15.2).symm
  subst e17
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref322 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref323 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v4 (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) (node (node v5 v5) (node (node v4 v4) v6)))) v1) := by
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

theorem ref324 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v4 (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) (node (node v5 v5) (node (node v4 v4) v6)))) v1) := by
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

theorem ref325 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v4 (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) (node (node v5 v5) (node (node v4 v4) v6)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref326 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v4 (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) (node (node v5 v5) (node (node v4 v4) v6)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref327 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref328 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3)) := by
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
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref329 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3)) := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := e15.1
  subst e16
  have e17 := (e15.2).symm
  subst e17
  have e18 := Tr.node.inj eb
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.2
  have e22 := Tr.node.inj e21.1
  have e23 := (e22.1).symm
  subst e23
  have e24 := Tr.node.inj e21.2
  have e25 := Tr.node.inj e24.1
  exact absurd (congrArg sz e25.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref330 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3)) := by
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
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref331 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3))) (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref332 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3))) (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref333 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3))) (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref334 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))) (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) v3))) (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref335 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref336 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref337 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2 := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref338 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref339 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node v5 v5) (node (node v4 v4) v6)))) v0) := by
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

theorem ref340 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node v5 v5) (node (node v4 v4) v6)))) v0) := by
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

theorem ref341 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node v5 v5) (node (node v4 v4) v6)))) v0) := by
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

theorem ref342 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node v4 (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) (node (node v5 v5) (node (node v4 v4) v6)))) v0) := by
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

theorem ref343 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref344 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2)) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref345 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2)) := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref346 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2)) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref347 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2))) (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref348 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2))) (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref349 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2))) (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  have e16 := e15.1
  subst e16
  exact absurd (congrArg sz e15.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref350 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) (node (node (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)) (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) v2))) (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node (node v5 v5) (node (node v0 v0) v6)))) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref351 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref352 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref353 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2) := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := (e15.2).symm
  subst e16
  have e17 := Tr.node.inj eb
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref354 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref355 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v3 v3) (node (node v2 v2) v4)))) (node (node v0 v0) v1)) := by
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

theorem ref356 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v3 v3) (node (node v2 v2) v4)))) (node (node v0 v0) v1)) := by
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

theorem ref357 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v3 v3) (node (node v2 v2) v4)))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref358 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v2 (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v3 v3) (node (node v2 v2) v4)))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref359 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref360 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2))) := by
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
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref361 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2))) := by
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := (e15.2).symm
  subst e16
  have e17 := Tr.node.inj eb
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.2
  have e21 := Tr.node.inj e20.1
  exact absurd (congrArg sz e21.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref362 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2))) := by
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
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref363 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref364 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref365 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref366 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) (node (node v1 v1) v2)))) (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v3 v3) (node (node v0 v0) v4)))) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref367 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref368 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref369 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4) := by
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
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref370 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref371 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref372 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref373 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref374 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref375 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref376 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4))) := by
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
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e14.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref377 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4))) := by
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
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e14.2
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref378 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4))) := by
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

theorem ref379 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref380 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref381 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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

theorem ref382 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v4 v4) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v1 v4)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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

theorem ref383 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref384 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref385 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1 := by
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
  have e8 := e6.2
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref386 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref387 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref388 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref389 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref390 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref391 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref392 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref393 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1)) := by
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
  have e8 := e6.2
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref394 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref395 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1))) (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref396 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1))) (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref397 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1))) (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref398 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) (node (node v0 v0) (node (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) v1))) (node (node (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3) (node (node v4 v4) v5)) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref399 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref400 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref401 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2 := by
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

theorem ref402 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref403 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4)) v1) := by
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

theorem ref404 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4)) v1) := by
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

theorem ref405 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref406 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v4)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref407 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2)) := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref408 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref409 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2)) := by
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

theorem ref410 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref411 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2))) (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref412 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2))) (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref413 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2))) (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref414 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) v2))) (node (node (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref415 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref416 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref417 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1 := by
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

theorem ref418 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref419 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4)) v0) := by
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

theorem ref420 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4)) v0) := by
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

theorem ref421 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4)) v0) := by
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

theorem ref422 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4) (node (node v5 v5) v6)) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v4)) v0) := by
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

theorem ref423 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref424 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref425 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1)) := by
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

theorem ref426 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref427 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) := by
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
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref428 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref429 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) := by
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
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref430 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) (node (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4) (node (node v5 v5) v6)) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4)) := by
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
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref431 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref432 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref433 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1) := by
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

theorem ref434 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref435 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)) := by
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

theorem ref436 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)) := by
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

theorem ref437 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref438 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref439 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1))) := by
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
  have e11 := Tr.node.inj e10.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref440 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref441 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1))) := by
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

theorem ref442 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref443 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref444 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref445 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) := by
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

theorem ref446 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node v0 v0) v1)))) (node (node (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) (node (node v3 v3) v4)) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref447 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref448 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref449 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4) := by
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

theorem ref450 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref451 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref452 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref453 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref454 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref455 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref456 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref457 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4))) := by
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

theorem ref458 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref459 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4)))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  have e12 := Tr.node.inj e8.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref460 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4)))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref461 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4)))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref462 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node v4 v4) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v0 v4)))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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

theorem ref463 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref464 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0 := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref465 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref466 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref467 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0) := by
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

theorem ref468 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref469 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0) := by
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

theorem ref470 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref471 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref472 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref473 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0)) := by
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
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref474 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref475 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref476 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref477 (v0 v1 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref478 (v0 v1 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v0))) (node (node (node v0 v0) v1) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref479 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref480 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2 := by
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
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref481 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref482 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref483 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 (node (node (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))))) v1) := by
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

theorem ref484 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 (node (node (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))))) v1) := by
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

theorem ref485 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 (node (node (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref486 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 (node (node (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3)))))) (node (node v2 v2) (node v0 (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node v0 v0) v3))))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref487 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref488 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2)) := by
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
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref489 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2)) := by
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
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e15.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref490 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref491 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref492 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref493 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref494 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) (node (node (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) v2))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3)))))) (node (node v0 v0) (node v1 (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref495 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref496 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1 := by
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
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref497 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref498 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref499 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 (node (node (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))))) v0) := by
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

theorem ref500 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 (node (node (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))))) v0) := by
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

theorem ref501 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 (node (node (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))))) v0) := by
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

theorem ref502 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 (node (node (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1)))) (node (node v2 v2) (node (node (node (node v0 v0) v1) (node (node (node v2 v2) (node v2 v2)) v3)) (node (node v0 v0) v1))))) v0) := by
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

theorem ref503 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref504 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1)) := by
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
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref505 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1)) := by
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
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref506 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref507 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1))) (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref508 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1))) (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref509 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1))) (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) := by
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
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref510 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) (node (node (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) v1))) (node v0 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node (node (node v1 v1) v2) (node (node (node v0 v0) (node v0 v0)) v3)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref511 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) : ¬ c4 (node (node v0 v0) v1) v2 := by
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

theorem ref512 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref513 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2) := by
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

theorem ref514 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2) := by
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref515 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref516 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node (node v1 v1) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref517 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node (node v1 v1) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref518 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node (node v1 v1) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref519 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node (node v1 v1) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref520 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref521 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2))) := by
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

theorem ref522 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2))) := by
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
  have e14 := Tr.node.inj e11.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref523 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref524 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref525 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref526 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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

theorem ref527 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v2 v2) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 v0) v1) v2)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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

theorem ref528 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref529 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref530 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref531 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref532 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1) := by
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

theorem ref533 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref534 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref535 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref536 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref537 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref538 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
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
  have e8 := e6.2
  subst e8
  have e9 := e5.2
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref539 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1)) (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref540 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref541 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref542 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref543 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref544 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref545 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref546 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2) := by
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

theorem ref547 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref548 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref549 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref550 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref551 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref552 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref553 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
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
  have e10 := e9.1
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref554 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref555 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref556 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref557 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1) := by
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

theorem ref558 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1) := by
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
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref559 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref560 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref561 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref562 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref563 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref564 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref565 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref566 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref567 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref568 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref569 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref570 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref571 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref572 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref573 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref574 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref575 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref576 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref577 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref578 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref579 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref580 (v0 v1 : Tr) : ¬ c1 v0 (node (node v0 v0) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref581 (v0 v1 : Tr) : ¬ c2 v0 (node (node v0 v0) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref582 (v0 v1 : Tr) : ¬ c3 v0 (node (node v0 v0) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref583 (v0 v1 : Tr) : ¬ c4 v0 (node (node v0 v0) (node v0 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref584 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node v0 v0) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref585 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node v0 v0) (node v0 v1))) v0 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref586 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node v0 v0) (node v0 v1))) v0 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref587 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node v0 v0) (node v0 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref588 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref589 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref590 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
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
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref591 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref592 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) := by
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

theorem ref593 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) := by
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

theorem ref594 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref595 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref596 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref597 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1)) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref598 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1)) := by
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
  have e13 := e10.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref599 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1)) := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref600 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref601 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref602 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref603 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref604 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref605 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref606 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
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

theorem ref607 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref608 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) := by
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

theorem ref609 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) := by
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

theorem ref610 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) := by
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

theorem ref611 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) := by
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

theorem ref612 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0)) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref613 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref614 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0)) := by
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

theorem ref615 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref616 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref617 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref618 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref619 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0))) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref620 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref621 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref622 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref623 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref624 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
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

theorem ref625 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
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

theorem ref626 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref627 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref628 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref629 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) := by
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

theorem ref630 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref631 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref632 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref633 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref634 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref635 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref636 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref637 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref638 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref639 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref640 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref641 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref642 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref643 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref644 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref645 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1))) := by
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

theorem ref646 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1))) := by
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

theorem ref647 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1))) := by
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

theorem ref648 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref649 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1)))) v0 := by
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
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref650 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1)))) v0 := by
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

theorem ref651 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node v2 v0) v1)))) v0 := by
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

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op (op v2 v1) v0)))) v1) v1) := by
  have hn9 := ref1 v0
  have hn10 := ref2 v0
  have hn11 := ref3 v0
  have hn12 := ref4 v0
  rw [op_free hn9 hn10 hn11 hn12]
  by_cases hm13 : c1 v2 v1
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v1 p1015 p1016]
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
  by_cases hm489 : c2 v2 v1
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
      have hn499 := ref303 p1102 v0 p1106 p1107 p1101 p1104
      have hn500 := ref304 p1102 v0 p1106 p1107 p1101 p1104
      have hn501 := ref305 p1102 v0 p1106 p1107 p1101 p1104
      have hn502 := ref306 p1102 v0 p1106 p1107 p1101 p1104
      rw [op_free hn499 hn500 hn501 hn502]
      have hn503 := ref307 v0 p1102 p1106 p1107 p1101 p1104
      have hn504 := ref308 v0 p1102 p1106 p1107 p1101 p1104
      have hn505 := ref309 v0 p1102 p1106 p1107 p1101 p1104
      have hn506 := ref310 v0 p1102 p1106 p1107 p1101 p1104
      rw [op_free hn503 hn504 hn505 hn506]
      have hn507 := ref311 p1102 v0 p1106 p1107 p1101 p1104
      have hn508 := ref312 p1102 v0 p1106 p1107 p1101 p1104
      have hn509 := ref313 p1102 v0 p1106 p1107 p1101 p1104
      have hn510 := ref314 p1102 v0 p1106 p1107 p1101 p1104
      rw [op_free hn507 hn508 hn509 hn510]
      have hn511 := ref315 p1102 v0 p1106 p1107 p1101 p1104
      have hn512 := ref316 p1102 v0 p1106 p1107 p1101 p1104
      have hn513 := ref317 p1102 v0 p1106 p1107 p1101 p1104
      have hn514 := ref318 p1102 v0 p1106 p1107 p1101 p1104
      rw [op_free hn511 hn512 hn513 hn514]
      rw [op_c1 (node p1102 (node (node (node (node v0 (node (node p1106 p1106) p1107)) v0) (node (node v0 (node (node p1106 p1106) p1107)) v0)) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) v0 (node (node p1102 (node (node (node (node v0 (node (node p1106 p1106) p1107)) v0) (node (node v0 (node (node p1106 p1106) p1107)) v0)) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) p1106)]
    by_cases hm515 : c2 p1103 v0
    · obtain ⟨p1108, p1109, p1110, p1111, ea516, eb517⟩ := c2_elim hm515
      have e518 := (ea516).symm
      subst e518
      have e519 := (eb517).symm
      subst e519
      rw [op_c2 p1108 p1109 p1110 p1111 hm494]
      have hn520 := ref319 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn521 := ref320 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn522 := ref321 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn523 := ref322 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      rw [op_free hn520 hn521 hn522 hn523]
      have hn524 := ref323 p1109 p1110 p1108 p1111 p1102 p1101 p1104
      have hn525 := ref324 p1109 p1110 p1108 p1111 p1102 p1101 p1104
      have hn526 := ref325 p1109 p1110 p1108 p1111 p1102 p1101 p1104
      have hn527 := ref326 p1109 p1110 p1108 p1111 p1102 p1101 p1104
      rw [op_free hn524 hn525 hn526 hn527]
      have hn528 := ref327 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn529 := ref328 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn530 := ref329 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn531 := ref330 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      rw [op_free hn528 hn529 hn530 hn531]
      have hn532 := ref331 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn533 := ref332 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn534 := ref333 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      have hn535 := ref334 p1102 p1108 p1109 p1110 p1111 p1101 p1104
      rw [op_free hn532 hn533 hn534 hn535]
      rw [op_c1 (node p1102 (node (node (node p1108 (node p1109 (node (node p1110 p1110) (node (node p1108 p1108) (node (node p1109 p1109) p1111))))) (node p1108 (node p1109 (node (node p1110 p1110) (node (node p1108 p1108) (node (node p1109 p1109) p1111)))))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node p1109 (node (node p1110 p1110) (node (node p1108 p1108) (node (node p1109 p1109) p1111)))) (node (node p1102 (node (node (node p1108 (node p1109 (node (node p1110 p1110) (node (node p1108 p1108) (node (node p1109 p1109) p1111))))) (node p1108 (node p1109 (node (node p1110 p1110) (node (node p1108 p1108) (node (node p1109 p1109) p1111)))))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) p1110)]
    by_cases hm536 : c3 p1103 v0
    · obtain ⟨p1112, p1113, p1114, p1115, ea537, eb538⟩ := c3_elim hm536
      have e539 := (ea537).symm
      subst e539
      have e540 := (eb538).symm
      subst e540
      rw [op_c3 p1112 p1113 p1114 p1115 hm494 hm515]
      have hn541 := ref335 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn542 := ref336 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn543 := ref337 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn544 := ref338 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      rw [op_free hn541 hn542 hn543 hn544]
      have hn545 := ref339 p1113 p1114 p1112 p1115 p1102 p1101 p1104
      have hn546 := ref340 p1113 p1114 p1112 p1115 p1102 p1101 p1104
      have hn547 := ref341 p1113 p1114 p1112 p1115 p1102 p1101 p1104
      have hn548 := ref342 p1113 p1114 p1112 p1115 p1102 p1101 p1104
      rw [op_free hn545 hn546 hn547 hn548]
      have hn549 := ref343 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn550 := ref344 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn551 := ref345 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn552 := ref346 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      rw [op_free hn549 hn550 hn551 hn552]
      have hn553 := ref347 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn554 := ref348 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn555 := ref349 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      have hn556 := ref350 p1102 p1112 p1113 p1114 p1115 p1101 p1104
      rw [op_free hn553 hn554 hn555 hn556]
      rw [op_c1 (node p1102 (node (node (node p1112 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114))) (node p1112 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)) (node (node p1102 (node (node (node p1112 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114))) (node p1112 (node (node (node (node p1113 p1113) p1114) (node (node p1112 p1112) p1115)) (node (node p1113 p1113) p1114)))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) p1113)]
    by_cases hm557 : c4 p1103 v0
    · obtain ⟨p1116, p1117, ea558, eb559⟩ := c4_elim hm557
      have e560 := (ea558).symm
      subst e560
      have e561 := (eb559).symm
      subst e561
      rw [op_c4 p1116 p1117 hm494 hm515 hm536]
      have hn562 := ref351 p1102 p1116 p1117 p1101 p1104
      have hn563 := ref352 p1102 p1116 p1117 p1101 p1104
      have hn564 := ref353 p1102 p1116 p1117 p1101 p1104
      have hn565 := ref354 p1102 p1116 p1117 p1101 p1104
      rw [op_free hn562 hn563 hn564 hn565]
      have hn566 := ref355 p1116 p1117 p1102 p1101 p1104
      have hn567 := ref356 p1116 p1117 p1102 p1101 p1104
      have hn568 := ref357 p1116 p1117 p1102 p1101 p1104
      have hn569 := ref358 p1116 p1117 p1102 p1101 p1104
      rw [op_free hn566 hn567 hn568 hn569]
      have hn570 := ref359 p1102 p1116 p1117 p1101 p1104
      have hn571 := ref360 p1102 p1116 p1117 p1101 p1104
      have hn572 := ref361 p1102 p1116 p1117 p1101 p1104
      have hn573 := ref362 p1102 p1116 p1117 p1101 p1104
      rw [op_free hn570 hn571 hn572 hn573]
      have hn574 := ref363 p1102 p1116 p1117 p1101 p1104
      have hn575 := ref364 p1102 p1116 p1117 p1101 p1104
      have hn576 := ref365 p1102 p1116 p1117 p1101 p1104
      have hn577 := ref366 p1102 p1116 p1117 p1101 p1104
      rw [op_free hn574 hn575 hn576 hn577]
      rw [op_c1 (node p1102 (node (node (node p1116 (node p1116 (node (node (node (node p1116 p1116) p1117) (node (node p1116 p1116) p1117)) (node (node p1116 p1116) p1117)))) (node p1116 (node p1116 (node (node (node (node p1116 p1116) p1117) (node (node p1116 p1116) p1117)) (node (node p1116 p1116) p1117))))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node p1116 (node (node (node (node p1116 p1116) p1117) (node (node p1116 p1116) p1117)) (node (node p1116 p1116) p1117))) (node (node p1102 (node (node (node p1116 (node p1116 (node (node (node (node p1116 p1116) p1117) (node (node p1116 p1116) p1117)) (node (node p1116 p1116) p1117)))) (node p1116 (node p1116 (node (node (node (node p1116 p1116) p1117) (node (node p1116 p1116) p1117)) (node (node p1116 p1116) p1117))))) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node (node p1116 p1116) p1117))]
    rw [op_free hm494 hm515 hm536 hm557]
    have hn578 := ref367 p1102 p1103 p1101 p1104 v0
    have hn579 := ref368 p1102 p1103 p1101 p1104 v0
    have hn580 := ref369 p1102 p1103 p1101 p1104 v0
    have hn581 := ref370 p1102 p1103 p1101 p1104 v0
    rw [op_free hn578 hn579 hn580 hn581]
    have hn582 := ref371 v0 p1102 p1103 p1101 p1104
    have hn583 := ref372 v0 p1102 p1103 p1101 p1104
    have hn584 := ref373 v0 p1102 p1103 p1101 p1104
    have hn585 := ref374 v0 p1102 p1103 p1101 p1104
    rw [op_free hn582 hn583 hn584 hn585]
    have hn586 := ref375 p1102 p1103 p1101 p1104 v0
    have hn587 := ref376 p1102 p1103 p1101 p1104 v0
    have hn588 := ref377 p1102 p1103 p1101 p1104 v0
    have hn589 := ref378 p1102 p1103 p1101 p1104 v0
    rw [op_free hn586 hn587 hn588 hn589]
    have hn590 := ref379 p1102 p1103 p1101 p1104 v0
    have hn591 := ref380 p1102 p1103 p1101 p1104 v0
    have hn592 := ref381 p1102 p1103 p1101 p1104 v0
    have hn593 := ref382 p1102 p1103 p1101 p1104 v0
    rw [op_free hn590 hn591 hn592 hn593]
    rw [op_c1 (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) v0 (node (node p1102 (node (node p1103 p1103) (node (node p1101 p1101) (node (node p1102 p1102) p1104)))) (node p1103 v0))]
  by_cases hm594 : c3 v2 v1
  · obtain ⟨p1118, p1119, p1120, p1121, ea595, eb596⟩ := c3_elim hm594
    have e597 := (ea595).symm
    subst e597
    have e598 := (eb596).symm
    subst e598
    rw [op_c3 p1118 p1119 p1120 p1121 hm13 hm489]
    by_cases hm599 : c1 p1119 v0
    · obtain ⟨p1122, p1123, p1124, ea600, eb601⟩ := c1_elim hm599
      have e602 := (ea600).symm
      subst e602
      have e603 := eb601
      subst e603
      rw [op_c1 v0 p1123 p1124]
      have hn604 := ref383 v0 p1123 p1124 p1120 p1118 p1121
      have hn605 := ref384 v0 p1123 p1124 p1120 p1118 p1121
      have hn606 := ref385 v0 p1123 p1124 p1120 p1118 p1121
      have hn607 := ref386 v0 p1123 p1124 p1120 p1118 p1121
      rw [op_free hn604 hn605 hn606 hn607]
      have hn608 := ref387 v0 p1123 p1124 p1120 p1118 p1121
      have hn609 := ref388 v0 p1123 p1124 p1120 p1118 p1121
      have hn610 := ref389 v0 p1123 p1124 p1120 p1118 p1121
      have hn611 := ref390 v0 p1123 p1124 p1120 p1118 p1121
      rw [op_free hn608 hn609 hn610 hn611]
      have hn612 := ref391 v0 p1123 p1124 p1120 p1118 p1121
      have hn613 := ref392 v0 p1123 p1124 p1120 p1118 p1121
      have hn614 := ref393 v0 p1123 p1124 p1120 p1118 p1121
      have hn615 := ref394 v0 p1123 p1124 p1120 p1118 p1121
      rw [op_free hn612 hn613 hn614 hn615]
      have hn616 := ref395 v0 p1123 p1124 p1120 p1118 p1121
      have hn617 := ref396 v0 p1123 p1124 p1120 p1118 p1121
      have hn618 := ref397 v0 p1123 p1124 p1120 p1118 p1121
      have hn619 := ref398 v0 p1123 p1124 p1120 p1118 p1121
      rw [op_free hn616 hn617 hn618 hn619]
      rw [op_c1 (node (node (node (node (node (node v0 (node (node p1123 p1123) p1124)) v0) (node (node v0 (node (node p1123 p1123) p1124)) v0)) p1120) (node (node p1118 p1118) p1121)) (node (node (node (node v0 (node (node p1123 p1123) p1124)) v0) (node (node v0 (node (node p1123 p1123) p1124)) v0)) p1120)) v0 (node (node (node (node (node (node (node v0 (node (node p1123 p1123) p1124)) v0) (node (node v0 (node (node p1123 p1123) p1124)) v0)) p1120) (node (node p1118 p1118) p1121)) (node (node (node (node v0 (node (node p1123 p1123) p1124)) v0) (node (node v0 (node (node p1123 p1123) p1124)) v0)) p1120)) p1123)]
    by_cases hm620 : c2 p1119 v0
    · obtain ⟨p1125, p1126, p1127, p1128, ea621, eb622⟩ := c2_elim hm620
      have e623 := (ea621).symm
      subst e623
      have e624 := (eb622).symm
      subst e624
      rw [op_c2 p1125 p1126 p1127 p1128 hm599]
      have hn625 := ref399 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn626 := ref400 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn627 := ref401 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn628 := ref402 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      rw [op_free hn625 hn626 hn627 hn628]
      have hn629 := ref403 p1126 p1127 p1125 p1128 p1120 p1118 p1121
      have hn630 := ref404 p1126 p1127 p1125 p1128 p1120 p1118 p1121
      have hn631 := ref405 p1126 p1127 p1125 p1128 p1120 p1118 p1121
      have hn632 := ref406 p1126 p1127 p1125 p1128 p1120 p1118 p1121
      rw [op_free hn629 hn630 hn631 hn632]
      have hn633 := ref407 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn634 := ref408 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn635 := ref409 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn636 := ref410 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      rw [op_free hn633 hn634 hn635 hn636]
      have hn637 := ref411 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn638 := ref412 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn639 := ref413 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      have hn640 := ref414 p1125 p1126 p1127 p1128 p1120 p1118 p1121
      rw [op_free hn637 hn638 hn639 hn640]
      rw [op_c1 (node (node (node (node (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128))))) (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128)))))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128))))) (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128)))))) p1120)) (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128)))) (node (node (node (node (node (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128))))) (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128)))))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128))))) (node p1125 (node p1126 (node (node p1127 p1127) (node (node p1125 p1125) (node (node p1126 p1126) p1128)))))) p1120)) p1127)]
    by_cases hm641 : c3 p1119 v0
    · obtain ⟨p1129, p1130, p1131, p1132, ea642, eb643⟩ := c3_elim hm641
      have e644 := (ea642).symm
      subst e644
      have e645 := (eb643).symm
      subst e645
      rw [op_c3 p1129 p1130 p1131 p1132 hm599 hm620]
      have hn646 := ref415 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn647 := ref416 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn648 := ref417 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn649 := ref418 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      rw [op_free hn646 hn647 hn648 hn649]
      have hn650 := ref419 p1130 p1131 p1129 p1132 p1120 p1118 p1121
      have hn651 := ref420 p1130 p1131 p1129 p1132 p1120 p1118 p1121
      have hn652 := ref421 p1130 p1131 p1129 p1132 p1120 p1118 p1121
      have hn653 := ref422 p1130 p1131 p1129 p1132 p1120 p1118 p1121
      rw [op_free hn650 hn651 hn652 hn653]
      have hn654 := ref423 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn655 := ref424 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn656 := ref425 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn657 := ref426 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      rw [op_free hn654 hn655 hn656 hn657]
      have hn658 := ref427 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn659 := ref428 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn660 := ref429 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      have hn661 := ref430 p1129 p1130 p1131 p1132 p1120 p1118 p1121
      rw [op_free hn658 hn659 hn660 hn661]
      rw [op_c1 (node (node (node (node (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131))) (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131)))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131))) (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131)))) p1120)) (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131)) (node (node (node (node (node (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131))) (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131)))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131))) (node p1129 (node (node (node (node p1130 p1130) p1131) (node (node p1129 p1129) p1132)) (node (node p1130 p1130) p1131)))) p1120)) p1130)]
    by_cases hm662 : c4 p1119 v0
    · obtain ⟨p1133, p1134, ea663, eb664⟩ := c4_elim hm662
      have e665 := (ea663).symm
      subst e665
      have e666 := (eb664).symm
      subst e666
      rw [op_c4 p1133 p1134 hm599 hm620 hm641]
      have hn667 := ref431 p1133 p1134 p1120 p1118 p1121
      have hn668 := ref432 p1133 p1134 p1120 p1118 p1121
      have hn669 := ref433 p1133 p1134 p1120 p1118 p1121
      have hn670 := ref434 p1133 p1134 p1120 p1118 p1121
      rw [op_free hn667 hn668 hn669 hn670]
      have hn671 := ref435 p1133 p1134 p1120 p1118 p1121
      have hn672 := ref436 p1133 p1134 p1120 p1118 p1121
      have hn673 := ref437 p1133 p1134 p1120 p1118 p1121
      have hn674 := ref438 p1133 p1134 p1120 p1118 p1121
      rw [op_free hn671 hn672 hn673 hn674]
      have hn675 := ref439 p1133 p1134 p1120 p1118 p1121
      have hn676 := ref440 p1133 p1134 p1120 p1118 p1121
      have hn677 := ref441 p1133 p1134 p1120 p1118 p1121
      have hn678 := ref442 p1133 p1134 p1120 p1118 p1121
      rw [op_free hn675 hn676 hn677 hn678]
      have hn679 := ref443 p1133 p1134 p1120 p1118 p1121
      have hn680 := ref444 p1133 p1134 p1120 p1118 p1121
      have hn681 := ref445 p1133 p1134 p1120 p1118 p1121
      have hn682 := ref446 p1133 p1134 p1120 p1118 p1121
      rw [op_free hn679 hn680 hn681 hn682]
      rw [op_c1 (node (node (node (node (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134)))) (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134))))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134)))) (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134))))) p1120)) (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134))) (node (node (node (node (node (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134)))) (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134))))) p1120) (node (node p1118 p1118) p1121)) (node (node (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134)))) (node p1133 (node p1133 (node (node (node (node p1133 p1133) p1134) (node (node p1133 p1133) p1134)) (node (node p1133 p1133) p1134))))) p1120)) (node (node p1133 p1133) p1134))]
    rw [op_free hm599 hm620 hm641 hm662]
    have hn683 := ref447 p1119 p1120 p1118 p1121 v0
    have hn684 := ref448 p1119 p1120 p1118 p1121 v0
    have hn685 := ref449 p1119 p1120 p1118 p1121 v0
    have hn686 := ref450 p1119 p1120 p1118 p1121 v0
    rw [op_free hn683 hn684 hn685 hn686]
    have hn687 := ref451 v0 p1119 p1120 p1118 p1121
    have hn688 := ref452 v0 p1119 p1120 p1118 p1121
    have hn689 := ref453 v0 p1119 p1120 p1118 p1121
    have hn690 := ref454 v0 p1119 p1120 p1118 p1121
    rw [op_free hn687 hn688 hn689 hn690]
    have hn691 := ref455 p1119 p1120 p1118 p1121 v0
    have hn692 := ref456 p1119 p1120 p1118 p1121 v0
    have hn693 := ref457 p1119 p1120 p1118 p1121 v0
    have hn694 := ref458 p1119 p1120 p1118 p1121 v0
    rw [op_free hn691 hn692 hn693 hn694]
    have hn695 := ref459 p1119 p1120 p1118 p1121 v0
    have hn696 := ref460 p1119 p1120 p1118 p1121 v0
    have hn697 := ref461 p1119 p1120 p1118 p1121 v0
    have hn698 := ref462 p1119 p1120 p1118 p1121 v0
    rw [op_free hn695 hn696 hn697 hn698]
    rw [op_c1 (node (node (node (node p1119 p1119) p1120) (node (node p1118 p1118) p1121)) (node (node p1119 p1119) p1120)) v0 (node (node (node (node (node p1119 p1119) p1120) (node (node p1118 p1118) p1121)) (node (node p1119 p1119) p1120)) (node p1119 v0))]
  by_cases hm699 : c4 v2 v1
  · obtain ⟨p1135, p1136, ea700, eb701⟩ := c4_elim hm699
    have e702 := (ea700).symm
    subst e702
    have e703 := (eb701).symm
    subst e703
    rw [op_c4 p1135 p1136 hm13 hm489 hm594]
    by_cases hm704 : c1 (node (node p1135 p1135) p1136) v0
    · obtain ⟨p1137, p1138, p1139, ea705, eb706⟩ := c1_elim hm704
      have e707 := Tr.node.inj ea705
      have e708 := Tr.node.inj e707.1
      have e709 := e708.1
      subst e709
      have e710 := (e708.2).symm
      subst e710
      have e711 := (e707.2).symm
      subst e711
      have e712 := (eb706).symm
      subst e712
      rw [op_c1 (node (node p1138 p1138) p1139) p1138 p1139]
      have hn713 := ref463 p1138 p1139
      have hn714 := ref464 p1138 p1139
      have hn715 := ref465 p1138 p1139
      have hn716 := ref466 p1138 p1139
      rw [op_free hn713 hn714 hn715 hn716]
      have hn717 := ref467 p1138 p1139
      have hn718 := ref468 p1138 p1139
      have hn719 := ref469 p1138 p1139
      have hn720 := ref470 p1138 p1139
      rw [op_free hn717 hn718 hn719 hn720]
      have hn721 := ref471 p1138 p1139
      have hn722 := ref472 p1138 p1139
      have hn723 := ref473 p1138 p1139
      have hn724 := ref474 p1138 p1139
      rw [op_free hn721 hn722 hn723 hn724]
      have hn725 := ref475 p1138 p1139
      have hn726 := ref476 p1138 p1139
      have hn727 := ref477 p1138 p1139
      have hn728 := ref478 p1138 p1139
      rw [op_free hn725 hn726 hn727 hn728]
      rw [op_c1 (node (node (node p1138 p1138) p1139) (node (node (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139)) (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139))) (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139)))) (node (node p1138 p1138) p1139) (node (node (node (node p1138 p1138) p1139) (node (node (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139)) (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139))) (node (node (node (node p1138 p1138) p1139) (node (node p1138 p1138) p1139)) (node (node p1138 p1138) p1139)))) p1138)]
    by_cases hm729 : c2 (node (node p1135 p1135) p1136) v0
    · obtain ⟨p1140, p1141, p1142, p1143, ea730, eb731⟩ := c2_elim hm729
      have e732 := Tr.node.inj ea730
      have e733 := e732.1
      subst e733
      have e734 := (e732.2).symm
      subst e734
      have e735 := (eb731).symm
      subst e735
      rw [op_c2 (node p1135 p1135) p1141 p1142 p1143 hm704]
      have hn736 := ref479 p1135 p1141 p1142 p1143
      have hn737 := ref480 p1135 p1141 p1142 p1143
      have hn738 := ref481 p1135 p1141 p1142 p1143
      have hn739 := ref482 p1135 p1141 p1142 p1143
      rw [op_free hn736 hn737 hn738 hn739]
      have hn740 := ref483 p1141 p1142 p1135 p1143
      have hn741 := ref484 p1141 p1142 p1135 p1143
      have hn742 := ref485 p1141 p1142 p1135 p1143
      have hn743 := ref486 p1141 p1142 p1135 p1143
      rw [op_free hn740 hn741 hn742 hn743]
      have hn744 := ref487 p1135 p1141 p1142 p1143
      have hn745 := ref488 p1135 p1141 p1142 p1143
      have hn746 := ref489 p1135 p1141 p1142 p1143
      have hn747 := ref490 p1135 p1141 p1142 p1143
      rw [op_free hn744 hn745 hn746 hn747]
      have hn748 := ref491 p1135 p1141 p1142 p1143
      have hn749 := ref492 p1135 p1141 p1142 p1143
      have hn750 := ref493 p1135 p1141 p1142 p1143
      have hn751 := ref494 p1135 p1141 p1142 p1143
      rw [op_free hn748 hn749 hn750 hn751]
      rw [op_c1 (node p1135 (node (node (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143))))) (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143)))))) (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143))))))) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143)))) (node (node p1135 (node (node (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143))))) (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143)))))) (node (node p1135 p1135) (node p1141 (node (node p1142 p1142) (node (node (node p1135 p1135) (node p1135 p1135)) (node (node p1141 p1141) p1143))))))) p1142)]
    by_cases hm752 : c3 (node (node p1135 p1135) p1136) v0
    · obtain ⟨p1144, p1145, p1146, p1147, ea753, eb754⟩ := c3_elim hm752
      have e755 := Tr.node.inj ea753
      have e756 := e755.1
      subst e756
      have e757 := (e755.2).symm
      subst e757
      have e758 := (eb754).symm
      subst e758
      rw [op_c3 (node p1135 p1135) p1145 p1146 p1147 hm704 hm729]
      have hn759 := ref495 p1135 p1145 p1146 p1147
      have hn760 := ref496 p1135 p1145 p1146 p1147
      have hn761 := ref497 p1135 p1145 p1146 p1147
      have hn762 := ref498 p1135 p1145 p1146 p1147
      rw [op_free hn759 hn760 hn761 hn762]
      have hn763 := ref499 p1145 p1146 p1135 p1147
      have hn764 := ref500 p1145 p1146 p1135 p1147
      have hn765 := ref501 p1145 p1146 p1135 p1147
      have hn766 := ref502 p1145 p1146 p1135 p1147
      rw [op_free hn763 hn764 hn765 hn766]
      have hn767 := ref503 p1135 p1145 p1146 p1147
      have hn768 := ref504 p1135 p1145 p1146 p1147
      have hn769 := ref505 p1135 p1145 p1146 p1147
      have hn770 := ref506 p1135 p1145 p1146 p1147
      rw [op_free hn767 hn768 hn769 hn770]
      have hn771 := ref507 p1135 p1145 p1146 p1147
      have hn772 := ref508 p1135 p1145 p1146 p1147
      have hn773 := ref509 p1135 p1145 p1146 p1147
      have hn774 := ref510 p1135 p1145 p1146 p1147
      rw [op_free hn771 hn772 hn773 hn774]
      rw [op_c1 (node p1135 (node (node (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146))) (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146)))) (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146))))) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146)) (node (node p1135 (node (node (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146))) (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146)))) (node (node p1135 p1135) (node (node (node (node p1145 p1145) p1146) (node (node (node p1135 p1135) (node p1135 p1135)) p1147)) (node (node p1145 p1145) p1146))))) p1145)]
    have hn775 := ref511 p1135 p1136 v0 hm489
    rw [op_free hm704 hm729 hm752 hn775]
    have hn776 := ref512 p1135 p1136 v0
    have hn777 := ref513 p1135 p1136 v0
    have hn778 := ref514 p1135 p1136 v0
    have hn779 := ref515 p1135 p1136 v0
    rw [op_free hn776 hn777 hn778 hn779]
    have hn780 := ref516 v0 p1135 p1136
    have hn781 := ref517 v0 p1135 p1136
    have hn782 := ref518 v0 p1135 p1136
    have hn783 := ref519 v0 p1135 p1136
    rw [op_free hn780 hn781 hn782 hn783]
    have hn784 := ref520 p1135 p1136 v0
    have hn785 := ref521 p1135 p1136 v0
    have hn786 := ref522 p1135 p1136 v0
    have hn787 := ref523 p1135 p1136 v0
    rw [op_free hn784 hn785 hn786 hn787]
    have hn788 := ref524 p1135 p1136 v0
    have hn789 := ref525 p1135 p1136 v0
    have hn790 := ref526 p1135 p1136 v0
    have hn791 := ref527 p1135 p1136 v0
    rw [op_free hn788 hn789 hn790 hn791]
    rw [op_c1 (node p1135 (node (node (node (node p1135 p1135) p1136) (node (node p1135 p1135) p1136)) (node (node p1135 p1135) p1136))) v0 (node (node p1135 (node (node (node (node p1135 p1135) p1136) (node (node p1135 p1135) p1136)) (node (node p1135 p1135) p1136))) (node (node (node p1135 p1135) p1136) v0))]
  rw [op_free hm13 hm489 hm594 hm699]
  by_cases hm792 : c1 (node v2 v1) v0
  · obtain ⟨p1148, p1149, p1150, ea793, eb794⟩ := c1_elim hm792
    have e795 := Tr.node.inj ea793
    have e796 := (e795.1).symm
    subst e796
    have e797 := e795.2
    subst e797
    have e798 := eb794
    subst e798
    rw [op_c1 v0 p1149 p1150]
    by_cases hm799 : c1 v0 p1149
    · obtain ⟨p1151, p1152, p1153, ea800, eb801⟩ := c1_elim hm799
      have e802 := (ea800).symm
      subst e802
      have e803 := eb801
      subst e803
      rw [op_c1 p1149 p1152 p1153]
      have hn804 := ref528 p1149 p1152 p1153
      have hn805 := ref529 p1149 p1152 p1153
      have hn806 := ref530 p1149 p1152 p1153
      have hn807 := ref531 p1149 p1152 p1153
      rw [op_free hn804 hn805 hn806 hn807]
      have hn808 := ref532 p1149 p1152 p1153
      have hn809 := ref533 p1149 p1152 p1153
      have hn810 := ref534 p1149 p1152 p1153
      have hn811 := ref535 p1149 p1152 p1153
      rw [op_free hn808 hn809 hn810 hn811]
      have hn812 := ref536 p1149 p1152 p1153
      have hn813 := ref537 p1149 p1152 p1153
      have hn814 := ref538 p1149 p1152 p1153
      have hn815 := ref539 p1149 p1152 p1153
      rw [op_free hn812 hn813 hn814 hn815]
      rw [op_c1 (node (node p1149 (node (node p1152 p1152) p1153)) p1149) (node (node p1149 (node (node p1152 p1152) p1153)) p1149) p1152]
    by_cases hm816 : c2 v0 p1149
    · obtain ⟨p1154, p1155, p1156, p1157, ea817, eb818⟩ := c2_elim hm816
      have e819 := (ea817).symm
      subst e819
      have e820 := (eb818).symm
      subst e820
      rw [op_c2 p1154 p1155 p1156 p1157 hm799]
      have hn821 := ref540 p1154 p1155 p1156 p1157
      have hn822 := ref541 p1154 p1155 p1156 p1157
      have hn823 := ref542 p1154 p1155 p1156 p1157
      have hn824 := ref543 p1154 p1155 p1156 p1157
      rw [op_free hn821 hn822 hn823 hn824]
      have hn825 := ref544 p1154 p1155 p1156 p1157
      have hn826 := ref545 p1154 p1155 p1156 p1157
      have hn827 := ref546 p1154 p1155 p1156 p1157
      have hn828 := ref547 p1154 p1155 p1156 p1157
      rw [op_free hn825 hn826 hn827 hn828]
      have hn829 := ref548 p1154 p1155 p1156 p1157
      have hn830 := ref549 p1154 p1155 p1156 p1157
      have hn831 := ref550 p1154 p1155 p1156 p1157
      have hn832 := ref551 p1154 p1155 p1156 p1157
      rw [op_free hn829 hn830 hn831 hn832]
      rw [op_c1 (node p1154 (node p1155 (node (node p1156 p1156) (node (node p1154 p1154) (node (node p1155 p1155) p1157))))) (node p1154 (node p1155 (node (node p1156 p1156) (node (node p1154 p1154) (node (node p1155 p1155) p1157))))) p1156]
    by_cases hm833 : c3 v0 p1149
    · obtain ⟨p1158, p1159, p1160, p1161, ea834, eb835⟩ := c3_elim hm833
      have e836 := (ea834).symm
      subst e836
      have e837 := (eb835).symm
      subst e837
      rw [op_c3 p1158 p1159 p1160 p1161 hm799 hm816]
      have hn838 := ref552 p1158 p1159 p1160 p1161
      have hn839 := ref553 p1158 p1159 p1160 p1161
      have hn840 := ref554 p1158 p1159 p1160 p1161
      have hn841 := ref555 p1158 p1159 p1160 p1161
      rw [op_free hn838 hn839 hn840 hn841]
      have hn842 := ref556 p1158 p1159 p1160 p1161
      have hn843 := ref557 p1158 p1159 p1160 p1161
      have hn844 := ref558 p1158 p1159 p1160 p1161
      have hn845 := ref559 p1158 p1159 p1160 p1161
      rw [op_free hn842 hn843 hn844 hn845]
      have hn846 := ref560 p1158 p1159 p1160 p1161
      have hn847 := ref561 p1158 p1159 p1160 p1161
      have hn848 := ref562 p1158 p1159 p1160 p1161
      have hn849 := ref563 p1158 p1159 p1160 p1161
      rw [op_free hn846 hn847 hn848 hn849]
      rw [op_c1 (node p1158 (node (node (node (node p1159 p1159) p1160) (node (node p1158 p1158) p1161)) (node (node p1159 p1159) p1160))) (node p1158 (node (node (node (node p1159 p1159) p1160) (node (node p1158 p1158) p1161)) (node (node p1159 p1159) p1160))) p1159]
    by_cases hm850 : c4 v0 p1149
    · obtain ⟨p1162, p1163, ea851, eb852⟩ := c4_elim hm850
      have e853 := (ea851).symm
      subst e853
      have e854 := (eb852).symm
      subst e854
      rw [op_c4 p1162 p1163 hm799 hm816 hm833]
      have hn855 := ref564 p1162 p1163
      have hn856 := ref565 p1162 p1163
      have hn857 := ref566 p1162 p1163
      have hn858 := ref567 p1162 p1163
      rw [op_free hn855 hn856 hn857 hn858]
      have hn859 := ref568 p1162 p1163
      have hn860 := ref569 p1162 p1163
      have hn861 := ref570 p1162 p1163
      have hn862 := ref571 p1162 p1163
      rw [op_free hn859 hn860 hn861 hn862]
      have hn863 := ref572 p1162 p1163
      have hn864 := ref573 p1162 p1163
      have hn865 := ref574 p1162 p1163
      have hn866 := ref575 p1162 p1163
      rw [op_free hn863 hn864 hn865 hn866]
      rw [op_c1 (node p1162 (node p1162 (node (node (node (node p1162 p1162) p1163) (node (node p1162 p1162) p1163)) (node (node p1162 p1162) p1163)))) (node p1162 (node p1162 (node (node (node (node p1162 p1162) p1163) (node (node p1162 p1162) p1163)) (node (node p1162 p1162) p1163)))) (node (node p1162 p1162) p1163)]
    rw [op_free hm799 hm816 hm833 hm850]
    have hn867 := ref576 v0 p1149
    have hn868 := ref577 v0 p1149
    have hn869 := ref578 v0 p1149
    have hn870 := ref579 v0 p1149
    rw [op_free hn867 hn868 hn869 hn870]
    have hn871 := ref580 v0 p1149
    have hn872 := ref581 v0 p1149
    have hn873 := ref582 v0 p1149
    have hn874 := ref583 v0 p1149
    rw [op_free hn871 hn872 hn873 hn874]
    have hn875 := ref584 v0 p1149
    have hn876 := ref585 v0 p1149
    have hn877 := ref586 v0 p1149
    have hn878 := ref587 v0 p1149
    rw [op_free hn875 hn876 hn877 hn878]
    rw [op_c1 v0 v0 (node v0 p1149)]
  by_cases hm879 : c2 (node v2 v1) v0
  · obtain ⟨p1164, p1165, p1166, p1167, ea880, eb881⟩ := c2_elim hm879
    have e882 := Tr.node.inj ea880
    have e883 := e882.1
    subst e883
    have e884 := (e882.2).symm
    subst e884
    have e885 := (eb881).symm
    subst e885
    rw [op_c2 v2 p1165 p1166 p1167 hm792]
    have hn886 := ref588 p1165 p1166 v2 p1167
    have hn887 := ref589 p1165 p1166 v2 p1167
    have hn888 := ref590 p1165 p1166 v2 p1167
    have hn889 := ref591 p1165 p1166 v2 p1167
    rw [op_free hn886 hn887 hn888 hn889]
    have hn890 := ref592 p1165 p1166 v2 p1167
    have hn891 := ref593 p1165 p1166 v2 p1167
    have hn892 := ref594 p1165 p1166 v2 p1167
    have hn893 := ref595 p1165 p1166 v2 p1167
    rw [op_free hn890 hn891 hn892 hn893]
    have hn894 := ref596 p1165 p1166 v2 p1167
    have hn895 := ref597 p1165 p1166 v2 p1167
    have hn896 := ref598 p1165 p1166 v2 p1167
    have hn897 := ref599 p1165 p1166 v2 p1167
    rw [op_free hn894 hn895 hn896 hn897]
    have hn898 := ref600 p1165 p1166 v2 p1167
    have hn899 := ref601 p1165 p1166 v2 p1167
    have hn900 := ref602 p1165 p1166 v2 p1167
    have hn901 := ref603 p1165 p1166 v2 p1167
    rw [op_free hn898 hn899 hn900 hn901]
    rw [op_c1 (node p1165 (node (node p1166 p1166) (node (node v2 v2) (node (node p1165 p1165) p1167)))) (node p1165 (node (node p1166 p1166) (node (node v2 v2) (node (node p1165 p1165) p1167)))) (node (node p1165 (node (node p1166 p1166) (node (node v2 v2) (node (node p1165 p1165) p1167)))) p1166)]
  by_cases hm902 : c3 (node v2 v1) v0
  · obtain ⟨p1168, p1169, p1170, p1171, ea903, eb904⟩ := c3_elim hm902
    have e905 := Tr.node.inj ea903
    have e906 := e905.1
    subst e906
    have e907 := (e905.2).symm
    subst e907
    have e908 := (eb904).symm
    subst e908
    rw [op_c3 v2 p1169 p1170 p1171 hm792 hm879]
    have hn909 := ref604 p1169 p1170 v2 p1171
    have hn910 := ref605 p1169 p1170 v2 p1171
    have hn911 := ref606 p1169 p1170 v2 p1171
    have hn912 := ref607 p1169 p1170 v2 p1171
    rw [op_free hn909 hn910 hn911 hn912]
    have hn913 := ref608 p1169 p1170 v2 p1171
    have hn914 := ref609 p1169 p1170 v2 p1171
    have hn915 := ref610 p1169 p1170 v2 p1171
    have hn916 := ref611 p1169 p1170 v2 p1171
    rw [op_free hn913 hn914 hn915 hn916]
    have hn917 := ref612 p1169 p1170 v2 p1171
    have hn918 := ref613 p1169 p1170 v2 p1171
    have hn919 := ref614 p1169 p1170 v2 p1171
    have hn920 := ref615 p1169 p1170 v2 p1171
    rw [op_free hn917 hn918 hn919 hn920]
    have hn921 := ref616 p1169 p1170 v2 p1171
    have hn922 := ref617 p1169 p1170 v2 p1171
    have hn923 := ref618 p1169 p1170 v2 p1171
    have hn924 := ref619 p1169 p1170 v2 p1171
    rw [op_free hn921 hn922 hn923 hn924]
    rw [op_c1 (node (node (node (node p1169 p1169) p1170) (node (node v2 v2) p1171)) (node (node p1169 p1169) p1170)) (node (node (node (node p1169 p1169) p1170) (node (node v2 v2) p1171)) (node (node p1169 p1169) p1170)) (node (node (node (node (node p1169 p1169) p1170) (node (node v2 v2) p1171)) (node (node p1169 p1169) p1170)) p1169)]
  by_cases hm925 : c4 (node v2 v1) v0
  · obtain ⟨p1172, p1173, ea926, eb927⟩ := c4_elim hm925
    have e928 := Tr.node.inj ea926
    have e929 := e928.1
    subst e929
    have e930 := (e928.2).symm
    subst e930
    have e931 := (eb927).symm
    subst e931
    rw [op_c4 v2 p1173 hm792 hm879 hm902]
    have hn932 := ref620 v2 p1173
    have hn933 := ref621 v2 p1173
    have hn934 := ref622 v2 p1173
    have hn935 := ref623 v2 p1173
    rw [op_free hn932 hn933 hn934 hn935]
    have hn936 := ref624 v2 p1173
    have hn937 := ref625 v2 p1173
    have hn938 := ref626 v2 p1173
    have hn939 := ref627 v2 p1173
    rw [op_free hn936 hn937 hn938 hn939]
    have hn940 := ref628 v2 p1173
    have hn941 := ref629 v2 p1173
    have hn942 := ref630 v2 p1173
    have hn943 := ref631 v2 p1173
    rw [op_free hn940 hn941 hn942 hn943]
    have hn944 := ref632 v2 p1173
    have hn945 := ref633 v2 p1173
    have hn946 := ref634 v2 p1173
    have hn947 := ref635 v2 p1173
    rw [op_free hn944 hn945 hn946 hn947]
    rw [op_c1 (node v2 (node (node (node (node v2 v2) p1173) (node (node v2 v2) p1173)) (node (node v2 v2) p1173))) (node v2 (node (node (node (node v2 v2) p1173) (node (node v2 v2) p1173)) (node (node v2 v2) p1173))) (node (node v2 (node (node (node (node v2 v2) p1173) (node (node v2 v2) p1173)) (node (node v2 v2) p1173))) (node (node v2 v2) p1173))]
  rw [op_free hm792 hm879 hm902 hm925]
  have hn948 := ref636 v1 v2 v0
  have hn949 := ref637 v1 v2 v0
  have hn950 := ref638 v1 v2 v0
  have hn951 := ref639 v1 v2 v0
  rw [op_free hn948 hn949 hn950 hn951]
  have hn952 := ref640 v0 v1 v2
  have hn953 := ref641 v0 v1 v2
  have hn954 := ref642 v0 v1 v2
  have hn955 := ref643 v0 v1 v2
  rw [op_free hn952 hn953 hn954 hn955]
  have hn956 := ref644 v1 v0 v2
  have hn957 := ref645 v1 v0 v2
  have hn958 := ref646 v1 v0 v2
  have hn959 := ref647 v1 v0 v2
  rw [op_free hn956 hn957 hn958 hn959]
  have hn960 := ref648 v1 v0 v2
  have hn961 := ref649 v1 v0 v2
  have hn962 := ref650 v1 v0 v2
  have hn963 := ref651 v1 v0 v2
  rw [op_free hn960 hn961 hn962 hn963]
  rw [op_c1 v1 v0 (node v1 (node (node v2 v1) v0))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v1 (mop (mop v2 v1) v0)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*((((x*(y*z))*y)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f v1 (f (f (f (f v0 (f v1 v2)) v1) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Af7284fbb38

#print axioms MDLab.TM10.Af7284fbb38.model
