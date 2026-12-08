/-!
# A term model for  x = ((y*((x*x)*((z*w)*(w*z))))*y)*y  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A756d9816f6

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

theorem ref5 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref6 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref7 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v0 (node (node v1 v1) v2)) v0) := by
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

theorem ref8 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v0 (node (node v1 v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref9 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v1 (node (node v1 (node (node v0 v0) v2)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref10 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v1 (node (node v1 (node (node v0 v0) v2)) v1)) := by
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
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref11 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v1 (node (node v1 (node (node v0 v0) v2)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref12 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v1 (node (node v1 (node (node v0 v0) v2)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 (node (node v2 (node (node v1 v1) v3)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 (node (node v2 (node (node v1 v1) v3)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 (node (node v2 (node (node v1 v1) v3)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 (node (node v2 (node (node v1 v1) v3)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref17 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref18 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref19 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref20 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref21 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))))) (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref22 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))))) (node (node (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref23 (v0 : Tr) : ¬ c1 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref24 (v0 : Tr) : ¬ c2 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref25 (v0 : Tr) : ¬ c3 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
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
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref26 (v0 : Tr) : ¬ c4 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref27 (v0 : Tr) : ¬ c1 (node v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref31 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref33 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) (node (node v0 v0) (node v1 (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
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
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) v0 := by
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
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := e13.1
  subst e14
  have e15 := (e13.2).symm
  subst e15
  have e16 := e9.2
  subst e16
  have e17 := Tr.node.inj eb
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref38 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node v3 (node (node v2 v2) v4)) v3))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) := by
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
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) := by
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

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref44 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref45 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node v0 v0) (node (node v2 v2) (node (node v1 v1) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4)))) (node v3 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4)))) (node v3 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4)))) (node v3 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4)))) (node v3 (node v2 (node (node v1 v1) (node (node v3 v3) (node (node v2 v2) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref51 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref52 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref53 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref55 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref56 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) := by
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

theorem ref57 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) := by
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref63 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref64 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))))))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3)))) (node v2 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v2 v2) (node (node v1 v1) v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))))))) := by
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
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref67 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) v0 := by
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
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref68 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref69 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5)))) (node v4 (node v3 (node (node v2 v2) (node (node v4 v4) (node (node v3 v3) v5))))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref70 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) := by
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
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref71 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref72 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) := by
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

theorem ref73 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref78 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref79 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref80 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref81 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref83 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref84 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref85 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))))) (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))))) (node (node (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) := by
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
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e13.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) := by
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
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref91 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref92 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref95 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))))) (node v0 (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1)) (node v2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) (node v0 v0)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref96 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) := by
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
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref97 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) v0 := by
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
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref99 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref100 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref101 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref102 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref103 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref104 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref105 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref106 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref107 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref108 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v1) (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref109 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref110 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref111 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref112 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref117 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref118 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) := by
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
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref119 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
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
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref120 (v0 : Tr) : ¬ c1 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 : Tr) : ¬ c2 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref122 (v0 : Tr) : ¬ c3 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref123 (v0 : Tr) : ¬ c4 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref124 (v0 : Tr) : ¬ c1 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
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

theorem ref125 (v0 : Tr) : ¬ c2 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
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
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref126 (v0 : Tr) : ¬ c3 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) := by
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

theorem ref127 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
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
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := (e5.2).symm
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref129 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) v0 := by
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
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref130 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) v0 := by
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
  have e12 := e11.1
  subst e12
  have e13 := (e11.2).symm
  subst e13
  have e14 := e10.2
  subst e14
  have e15 := Tr.node.inj eb
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref131 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) v0 := by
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
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := (e6.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref132 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref133 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref134 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref135 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref136 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref137 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref138 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref139 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref140 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref141 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref142 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref143 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref144 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)))) (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref145 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)))) (node (node (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref146 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) := by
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
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref147 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) := by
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
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref148 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref149 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) v0 := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref151 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) v0 := by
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
  exact absurd (congrArg sz e11.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref152 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 (node (node v2 (node (node v3 v3) v4)) v2)) v3))) v0 := by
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
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref153 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v1 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref154 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v1 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref155 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref156 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref157 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref158 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref159 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref160 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref161 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref162 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref163 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref164 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref165 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)))) (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref166 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)))) (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) := by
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
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref167 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) := by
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
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref168 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) := by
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
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := (e14.1).symm
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref169 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3)) := by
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
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e11.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref170 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) v0 := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref172 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) v0 := by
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
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) (node v4 (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) v3))) v0 := by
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
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e12.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v0 := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v0 := by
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref178 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref179 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref180 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref181 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref182 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref183 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref184 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref185 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref186 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)))) (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref187 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)))) (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) := by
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
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref188 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) := by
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
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref189 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) := by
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
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref190 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2)) := by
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
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := (e11.2).symm
  subst e14
  have e15 := e6.2
  subst e15
  have e16 := Tr.node.inj e5.2
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref191 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref192 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) v0 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref193 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) v0 := by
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
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref194 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) (node v4 (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) v2))) v0 := by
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
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  have e15 := (e12.2).symm
  subst e15
  have e16 := e7.2
  subst e16
  have e17 := Tr.node.inj e6.2
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref195 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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

theorem ref196 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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

theorem ref197 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref198 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref199 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref200 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref201 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref202 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref203 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref204 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref205 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref206 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref207 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref208 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) := by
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
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref209 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) := by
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
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref210 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) := by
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
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref211 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3))) := by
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
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref212 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref213 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) v0 := by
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
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref214 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) v0 := by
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
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.2
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref215 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v2 v2) v3)))) v0 := by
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
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := Tr.node.inj e10.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref216 (v0 v1 : Tr) : ¬ c1 (node v0 v1) (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref217 (v0 v1 : Tr) : ¬ c2 (node v0 v1) (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref218 (v0 v1 : Tr) : ¬ c3 (node v0 v1) (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref219 (v0 v1 : Tr) : ¬ c4 (node v0 v1) (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref220 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v2) (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref221 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v2) (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref222 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v2) (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref223 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v2) (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref224 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref225 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref228 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref229 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v1 v1) (node (node v2 v3) (node v3 v2))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) := by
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
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref230 (v0 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref231 (v0 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref232 (v0 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref233 (v0 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref234 (v0 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref235 (v0 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref236 (v0 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref237 (v0 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref238 (v0 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref239 (v0 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref240 (v0 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref241 (v0 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref242 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node v2 v3) (node v3 v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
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
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref243 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref244 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) v0 := by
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
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := e11.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.2
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref245 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) v0 := by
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
  have e13 := (e11.2).symm
  subst e13
  have e14 := e10.2
  subst e14
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref246 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v3) (node v3 v2)))) v0 := by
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
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) (op v3 v2)))) v1) v1) := by
  have hn9 := ref1 v0
  have hn10 := ref2 v0
  have hn11 := ref3 v0
  have hn12 := ref4 v0
  rw [op_free hn9 hn10 hn11 hn12]
  by_cases hm13 : c1 v2 v3
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v3 p1015 p1016]
    have hn18 := ref5 v3 p1015 p1016
    have hn19 := ref6 v3 p1015 p1016
    have hn20 := ref7 v3 p1015 p1016
    have hn21 := ref8 v3 p1015 p1016
    rw [op_free hn18 hn19 hn20 hn21]
    have hn22 := ref9 p1015 v3 p1016
    have hn23 := ref10 p1015 v3 p1016
    have hn24 := ref11 p1015 v3 p1016
    have hn25 := ref12 p1015 v3 p1016
    rw [op_free hn22 hn23 hn24 hn25]
    have hn26 := ref13 v0 p1015 v3 p1016
    have hn27 := ref14 v0 p1015 v3 p1016
    have hn28 := ref15 v0 p1015 v3 p1016
    have hn29 := ref16 v0 p1015 v3 p1016
    rw [op_free hn26 hn27 hn28 hn29]
    by_cases hm30 : c1 v1 (node (node v0 v0) (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3))))
    · obtain ⟨p1017, p1018, p1019, ea31, eb32⟩ := c1_elim hm30
      have e33 := (ea31).symm
      subst e33
      have e34 := eb32
      subst e34
      rw [op_c1 (node (node v0 v0) (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3)))) p1018 p1019]
      have hn35 := ref17 p1018 v0 p1015 v3 p1016 p1019
      have hn36 := ref18 p1018 v0 p1015 v3 p1016 p1019
      have hn37 := ref19 p1018 v0 p1015 v3 p1016 p1019
      have hn38 := ref20 p1018 v0 p1015 v3 p1016 p1019
      rw [op_free hn35 hn36 hn37 hn38]
      have hn39 := ref21 p1018 v0 p1015 v3 p1016 p1019
      have hn40 := ref22 p1018 v0 p1015 v3 p1016 p1019
      rw [op_c3 p1018 v0 (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3))) p1019 hn39 hn40]
    by_cases hm41 : c2 v1 (node (node v0 v0) (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3))))
    · obtain ⟨p1020, p1021, p1022, p1023, ea42, eb43⟩ := c2_elim hm41
      have e44 := (ea42).symm
      subst e44
      have e45 := Tr.node.inj eb43
      have e46 := e45.1
      subst e46
      have e47 := Tr.node.inj e45.2
      have e48 := (e47.1).symm
      subst e48
      have e49 := Tr.node.inj e47.2
      have e50 := (e49.1).symm
      subst e50
      have e51 := Tr.node.inj e49.2
      have e52 := Tr.node.inj e51.1
      have e53 := Tr.node.inj e52.1
      have e54 := (e53.1).symm
      subst e54
      have e55 := Tr.node.inj e52.2
      have e56 := e55.1
      subst e56
      have e57 := (e55.2).symm
      subst e57
      have e58 := e51.2
      subst e58
      rw [op_c2 (node (node p1022 p1022) (node p1022 p1022)) (node (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022))) p1022 (node (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022))) hm30]
      have hn59 := ref23 p1022
      have hn60 := ref24 p1022
      have hn61 := ref25 p1022
      have hn62 := ref26 p1022
      rw [op_free hn59 hn60 hn61 hn62]
      have hn63 := ref27 p1022
      rw [op_c2 p1022 (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022)) (node (node (node (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022))) (node (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022)))) (node (node (node p1022 p1022) (node p1022 p1022)) (node (node p1022 p1022) (node p1022 p1022)))) hn63]
    by_cases hm64 : c3 v1 (node (node v0 v0) (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3))))
    · obtain ⟨p1024, p1025, p1026, p1027, ea65, eb66⟩ := c3_elim hm64
      have e67 := (ea65).symm
      subst e67
      have e68 := Tr.node.inj eb66
      have e69 := Tr.node.inj e68.1
      have e70 := (e69.1).symm
      subst e70
      have e71 := Tr.node.inj e69.2
      have e72 := Tr.node.inj e71.1
      have e73 := (e72.1).symm
      subst e73
      have e74 := e71.2
      subst e74
      have e75 := Tr.node.inj e68.2
      have e76 := (e75.1).symm
      subst e76
      have e77 := e75.2
      subst e77
      rw [op_c3 p1024 p1024 (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)) hm30 hm41]
      have hn78 := ref28 p1024 v3 p1016
      have hn79 := ref29 p1024 v3 p1016
      have hn80 := ref30 p1024 v3 p1016
      have hn81 := ref31 p1024 v3 p1016
      rw [op_free hn78 hn79 hn80 hn81]
      have hn82 := ref32 p1024 v3 p1016
      by_cases hm83 : c2 (node p1024 (node p1024 (node (node (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3))) (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)))) (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)))))) (node p1024 (node (node (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3))) (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)))) (node (node p1024 p1024) (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)))))
      · obtain ⟨p1028, p1029, p1030, p1031, ea84, eb85⟩ := c2_elim hm83
        have e86 := Tr.node.inj ea84
        have e87 := e86.1
        subst e87
        have e88 := Tr.node.inj e86.2
        have e89 := e88.1
        subst e89
        have e90 := Tr.node.inj e88.2
        have e91 := Tr.node.inj e90.1
        have e92 := e91.1
        subst e92
        have e93 := Tr.node.inj e90.2
        have e94 := Tr.node.inj e93.2
        have e95 := (e94.1).symm
        subst e95
        have e96 := e94.2
        subst e96
        rw [op_c2 p1024 p1024 (node (node p1024 p1024) (node (node p1024 p1024) (node (node (node p1024 p1024) (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) (node p1024 p1024)))) (node (node (node p1024 p1024) (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) (node p1024 p1024)) hn82]
      have hn97 := ref33 p1024 v3 p1016
      rw [op_c4 p1024 (node v3 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3)) hn82 hm83 hn97]
    have hn98 := ref34 v1 v0 p1015 v3 p1016
    rw [op_free hm30 hm41 hm64 hn98]
    have hn99 := ref35 v1 v0 p1015 v3 p1016
    have hn100 := ref36 v1 v0 p1015 v3 p1016
    have hn101 := ref37 v1 v0 p1015 v3 p1016
    have hn102 := ref38 v1 v0 p1015 v3 p1016
    rw [op_free hn99 hn100 hn101 hn102]
    rw [op_c1 v1 v0 (node p1015 (node v3 (node (node v3 (node (node p1015 p1015) p1016)) v3)))]
  by_cases hm103 : c2 v2 v3
  · obtain ⟨p1032, p1033, p1034, p1035, ea104, eb105⟩ := c2_elim hm103
    have e106 := (ea104).symm
    subst e106
    have e107 := (eb105).symm
    subst e107
    rw [op_c2 p1032 p1033 p1034 p1035 hm13]
    have hn108 := ref39 p1033 p1034 p1032 p1035
    have hn109 := ref40 p1033 p1034 p1032 p1035
    have hn110 := ref41 p1033 p1034 p1032 p1035
    have hn111 := ref42 p1033 p1034 p1032 p1035
    rw [op_free hn108 hn109 hn110 hn111]
    have hn112 := ref43 p1034 p1033 p1032 p1035
    have hn113 := ref44 p1034 p1033 p1032 p1035
    have hn114 := ref45 p1034 p1033 p1032 p1035
    have hn115 := ref46 p1034 p1033 p1032 p1035
    rw [op_free hn112 hn113 hn114 hn115]
    have hn116 := ref47 v0 p1034 p1033 p1032 p1035
    have hn117 := ref48 v0 p1034 p1033 p1032 p1035
    have hn118 := ref49 v0 p1034 p1033 p1032 p1035
    have hn119 := ref50 v0 p1034 p1033 p1032 p1035
    rw [op_free hn116 hn117 hn118 hn119]
    by_cases hm120 : c1 v1 (node (node v0 v0) (node p1034 (node (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035))))))))
    · obtain ⟨p1036, p1037, p1038, ea121, eb122⟩ := c1_elim hm120
      have e123 := (ea121).symm
      subst e123
      have e124 := eb122
      subst e124
      rw [op_c1 (node (node v0 v0) (node p1034 (node (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))))))) p1037 p1038]
      have hn125 := ref51 p1037 v0 p1034 p1033 p1032 p1035 p1038
      have hn126 := ref52 p1037 v0 p1034 p1033 p1032 p1035 p1038
      have hn127 := ref53 p1037 v0 p1034 p1033 p1032 p1035 p1038
      have hn128 := ref54 p1037 v0 p1034 p1033 p1032 p1035 p1038
      rw [op_free hn125 hn126 hn127 hn128]
      have hn129 := ref55 p1037 v0 p1034 p1033 p1032 p1035 p1038
      have hn130 := ref56 p1037 v0 p1034 p1033 p1032 p1035 p1038
      rw [op_c3 p1037 v0 (node p1034 (node (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035))))))) p1038 hn129 hn130]
    have hn131 := ref57 v1 v0 p1034 p1033 p1032 p1035
    by_cases hm132 : c3 v1 (node (node v0 v0) (node p1034 (node (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035))))))))
    · obtain ⟨p1039, p1040, p1041, p1042, ea133, eb134⟩ := c3_elim hm132
      have e135 := (ea133).symm
      subst e135
      have e136 := Tr.node.inj eb134
      have e137 := Tr.node.inj e136.1
      have e138 := (e137.1).symm
      subst e138
      have e139 := Tr.node.inj e137.2
      have e140 := Tr.node.inj e139.1
      have e141 := (e140.1).symm
      subst e141
      have e142 := e139.2
      subst e142
      have e143 := Tr.node.inj e136.2
      have e144 := (e143.1).symm
      subst e144
      have e145 := e143.2
      subst e145
      rw [op_c3 p1039 p1039 (node (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))))) (node (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))))) hm120 hn131]
      have hn146 := ref58 p1039 p1033 p1032 p1035
      have hn147 := ref59 p1039 p1033 p1032 p1035
      have hn148 := ref60 p1039 p1033 p1032 p1035
      have hn149 := ref61 p1039 p1033 p1032 p1035
      rw [op_free hn146 hn147 hn148 hn149]
      have hn150 := ref62 p1039 p1033 p1032 p1035
      have hn151 := ref63 p1039 p1033 p1032 p1035
      have hn152 := ref64 p1039 p1033 p1032 p1035
      rw [op_c4 p1039 (node (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))))) hn150 hn151 hn152]
    have hn153 := ref65 v1 v0 p1034 p1033 p1032 p1035
    rw [op_free hm120 hn131 hm132 hn153]
    have hn154 := ref66 v1 v0 p1034 p1033 p1032 p1035
    have hn155 := ref67 v1 v0 p1034 p1033 p1032 p1035
    have hn156 := ref68 v1 v0 p1034 p1033 p1032 p1035
    have hn157 := ref69 v1 v0 p1034 p1033 p1032 p1035
    rw [op_free hn154 hn155 hn156 hn157]
    rw [op_c1 v1 v0 (node p1034 (node (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))) (node p1032 (node p1033 (node (node p1034 p1034) (node (node p1032 p1032) (node (node p1033 p1033) p1035)))))))]
  by_cases hm158 : c3 v2 v3
  · obtain ⟨p1043, p1044, p1045, p1046, ea159, eb160⟩ := c3_elim hm158
    have e161 := (ea159).symm
    subst e161
    have e162 := (eb160).symm
    subst e162
    rw [op_c3 p1043 p1044 p1045 p1046 hm13 hm103]
    have hn163 := ref70 p1044 p1045 p1043 p1046
    have hn164 := ref71 p1044 p1045 p1043 p1046
    have hn165 := ref72 p1044 p1045 p1043 p1046
    have hn166 := ref73 p1044 p1045 p1043 p1046
    rw [op_free hn163 hn164 hn165 hn166]
    have hn167 := ref74 p1044 p1045 p1043 p1046
    have hn168 := ref75 p1044 p1045 p1043 p1046
    have hn169 := ref76 p1044 p1045 p1043 p1046
    have hn170 := ref77 p1044 p1045 p1043 p1046
    rw [op_free hn167 hn168 hn169 hn170]
    have hn171 := ref78 v0 p1044 p1045 p1043 p1046
    have hn172 := ref79 v0 p1044 p1045 p1043 p1046
    have hn173 := ref80 v0 p1044 p1045 p1043 p1046
    have hn174 := ref81 v0 p1044 p1045 p1043 p1046
    rw [op_free hn171 hn172 hn173 hn174]
    by_cases hm175 : c1 v1 (node (node v0 v0) (node p1044 (node (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)) (node p1043 (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045))))))
    · obtain ⟨p1047, p1048, p1049, ea176, eb177⟩ := c1_elim hm175
      have e178 := (ea176).symm
      subst e178
      have e179 := eb177
      subst e179
      rw [op_c1 (node (node v0 v0) (node p1044 (node (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)) (node p1043 (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)))))) p1048 p1049]
      have hn180 := ref82 p1048 v0 p1044 p1045 p1043 p1046 p1049
      have hn181 := ref83 p1048 v0 p1044 p1045 p1043 p1046 p1049
      have hn182 := ref84 p1048 v0 p1044 p1045 p1043 p1046 p1049
      have hn183 := ref85 p1048 v0 p1044 p1045 p1043 p1046 p1049
      rw [op_free hn180 hn181 hn182 hn183]
      have hn184 := ref86 p1048 v0 p1044 p1045 p1043 p1046 p1049
      have hn185 := ref87 p1048 v0 p1044 p1045 p1043 p1046 p1049
      rw [op_c3 p1048 v0 (node p1044 (node (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)) (node p1043 (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045))))) p1049 hn184 hn185]
    have hn186 := ref88 v1 v0 p1044 p1045 p1043 p1046
    by_cases hm187 : c3 v1 (node (node v0 v0) (node p1044 (node (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)) (node p1043 (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045))))))
    · obtain ⟨p1050, p1051, p1052, p1053, ea188, eb189⟩ := c3_elim hm187
      have e190 := (ea188).symm
      subst e190
      have e191 := Tr.node.inj eb189
      have e192 := Tr.node.inj e191.1
      have e193 := (e192.1).symm
      subst e193
      have e194 := Tr.node.inj e192.2
      have e195 := Tr.node.inj e194.1
      have e196 := (e195.1).symm
      subst e196
      have e197 := e194.2
      subst e197
      have e198 := Tr.node.inj e191.2
      have e199 := (e198.1).symm
      subst e199
      have e200 := e198.2
      subst e200
      rw [op_c3 p1050 p1050 (node (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)) (node p1043 (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)))) (node (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)) (node p1043 (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)))) hm175 hn186]
      have hn201 := ref89 p1050 p1045 p1043 p1046
      have hn202 := ref90 p1050 p1045 p1043 p1046
      have hn203 := ref91 p1050 p1045 p1043 p1046
      have hn204 := ref92 p1050 p1045 p1043 p1046
      rw [op_free hn201 hn202 hn203 hn204]
      have hn205 := ref93 p1050 p1045 p1043 p1046
      have hn206 := ref94 p1050 p1045 p1043 p1046
      have hn207 := ref95 p1050 p1045 p1043 p1046
      rw [op_c4 p1050 (node (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)) (node p1043 (node (node (node (node (node p1050 p1050) (node p1050 p1050)) p1045) (node (node p1043 p1043) p1046)) (node (node (node p1050 p1050) (node p1050 p1050)) p1045)))) hn205 hn206 hn207]
    have hn208 := ref96 v1 v0 p1044 p1045 p1043 p1046
    rw [op_free hm175 hn186 hm187 hn208]
    have hn209 := ref97 v1 v0 p1044 p1045 p1043 p1046
    have hn210 := ref98 v1 v0 p1044 p1045 p1043 p1046
    have hn211 := ref99 v1 v0 p1044 p1045 p1043 p1046
    have hn212 := ref100 v1 v0 p1044 p1045 p1043 p1046
    rw [op_free hn209 hn210 hn211 hn212]
    rw [op_c1 v1 v0 (node p1044 (node (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)) (node p1043 (node (node (node (node p1044 p1044) p1045) (node (node p1043 p1043) p1046)) (node (node p1044 p1044) p1045)))))]
  by_cases hm213 : c4 v2 v3
  · obtain ⟨p1054, p1055, ea214, eb215⟩ := c4_elim hm213
    have e216 := (ea214).symm
    subst e216
    have e217 := (eb215).symm
    subst e217
    rw [op_c4 p1054 p1055 hm13 hm103 hm158]
    have hn218 := ref101 p1054 p1055
    have hn219 := ref102 p1054 p1055
    have hn220 := ref103 p1054 p1055
    have hn221 := ref104 p1054 p1055
    rw [op_free hn218 hn219 hn220 hn221]
    have hn222 := ref105 p1054 p1055
    have hn223 := ref106 p1054 p1055
    have hn224 := ref107 p1054 p1055
    have hn225 := ref108 p1054 p1055
    rw [op_free hn222 hn223 hn224 hn225]
    have hn226 := ref109 v0 p1054 p1055
    have hn227 := ref110 v0 p1054 p1055
    have hn228 := ref111 v0 p1054 p1055
    have hn229 := ref112 v0 p1054 p1055
    rw [op_free hn226 hn227 hn228 hn229]
    by_cases hm230 : c1 v1 (node (node v0 v0) (node (node (node p1054 p1054) p1055) (node (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055)))))))
    · obtain ⟨p1056, p1057, p1058, ea231, eb232⟩ := c1_elim hm230
      have e233 := (ea231).symm
      subst e233
      have e234 := eb232
      subst e234
      rw [op_c1 (node (node v0 v0) (node (node (node p1054 p1054) p1055) (node (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))))))) p1057 p1058]
      have hn235 := ref113 p1057 v0 p1054 p1055 p1058
      have hn236 := ref114 p1057 v0 p1054 p1055 p1058
      have hn237 := ref115 p1057 v0 p1054 p1055 p1058
      have hn238 := ref116 p1057 v0 p1054 p1055 p1058
      rw [op_free hn235 hn236 hn237 hn238]
      have hn239 := ref117 p1057 v0 p1054 p1055 p1058
      have hn240 := ref118 p1057 v0 p1054 p1055 p1058
      rw [op_c3 p1057 v0 (node (node (node p1054 p1054) p1055) (node (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055)))))) p1058 hn239 hn240]
    have hn241 := ref119 v1 v0 p1054 p1055
    by_cases hm242 : c3 v1 (node (node v0 v0) (node (node (node p1054 p1054) p1055) (node (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055)))))))
    · obtain ⟨p1059, p1060, p1061, p1062, ea243, eb244⟩ := c3_elim hm242
      have e245 := (ea243).symm
      subst e245
      have e246 := Tr.node.inj eb244
      have e247 := Tr.node.inj e246.1
      have e248 := (e247.1).symm
      subst e248
      have e249 := Tr.node.inj e247.2
      have e250 := Tr.node.inj e249.1
      have e251 := (e250.1).symm
      subst e251
      have e252 := e249.2
      subst e252
      have e253 := Tr.node.inj e246.2
      have e254 := Tr.node.inj e253.1
      have e255 := e254.1
      subst e255
      have e256 := (e254.2).symm
      subst e256
      have e257 := e253.2
      subst e257
      rw [op_c3 (node p1054 p1054) (node p1054 p1054) (node (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))))) (node (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))))) hm230 hn241]
      have hn258 := ref120 p1054
      have hn259 := ref121 p1054
      have hn260 := ref122 p1054
      have hn261 := ref123 p1054
      rw [op_free hn258 hn259 hn260 hn261]
      have hn262 := ref124 p1054
      have hn263 := ref125 p1054
      have hn264 := ref126 p1054
      rw [op_c4 (node p1054 p1054) (node (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node p1054 p1054) (node p1054 p1054)))))) hn262 hn263 hn264]
    have hn265 := ref127 v1 v0 p1054 p1055
    rw [op_free hm230 hn241 hm242 hn265]
    have hn266 := ref128 v1 v0 p1054 p1055
    have hn267 := ref129 v1 v0 p1054 p1055
    have hn268 := ref130 v1 v0 p1054 p1055
    have hn269 := ref131 v1 v0 p1054 p1055
    rw [op_free hn266 hn267 hn268 hn269]
    rw [op_c1 v1 v0 (node (node (node p1054 p1054) p1055) (node (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))) (node p1054 (node p1054 (node (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1055)) (node (node p1054 p1054) p1055))))))]
  rw [op_free hm13 hm103 hm158 hm213]
  by_cases hm270 : c1 v3 v2
  · obtain ⟨p1063, p1064, p1065, ea271, eb272⟩ := c1_elim hm270
    have e273 := (ea271).symm
    subst e273
    have e274 := eb272
    subst e274
    rw [op_c1 v2 p1064 p1065]
    have hn275 := ref132 v2 p1064 p1065
    have hn276 := ref133 v2 p1064 p1065
    have hn277 := ref134 v2 p1064 p1065
    have hn278 := ref135 v2 p1064 p1065
    rw [op_free hn275 hn276 hn277 hn278]
    have hn279 := ref136 v0 v2 p1064 p1065
    have hn280 := ref137 v0 v2 p1064 p1065
    have hn281 := ref138 v0 v2 p1064 p1065
    have hn282 := ref139 v0 v2 p1064 p1065
    rw [op_free hn279 hn280 hn281 hn282]
    by_cases hm283 : c1 v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p1064 p1064) p1065)) v2)) p1064))
    · obtain ⟨p1066, p1067, p1068, ea284, eb285⟩ := c1_elim hm283
      have e286 := (ea284).symm
      subst e286
      have e287 := eb285
      subst e287
      rw [op_c1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p1064 p1064) p1065)) v2)) p1064)) p1067 p1068]
      have hn288 := ref140 p1067 v0 v2 p1064 p1065 p1068
      have hn289 := ref141 p1067 v0 v2 p1064 p1065 p1068
      have hn290 := ref142 p1067 v0 v2 p1064 p1065 p1068
      have hn291 := ref143 p1067 v0 v2 p1064 p1065 p1068
      rw [op_free hn288 hn289 hn290 hn291]
      have hn292 := ref144 p1067 v0 v2 p1064 p1065 p1068
      have hn293 := ref145 p1067 v0 v2 p1064 p1065 p1068
      rw [op_c3 p1067 v0 (node (node v2 (node (node v2 (node (node p1064 p1064) p1065)) v2)) p1064) p1068 hn292 hn293]
    have hn294 := ref146 v1 v0 v2 p1064 p1065
    have hn295 := ref147 v1 v0 v2 p1064 p1065
    have hn296 := ref148 v1 v0 v2 p1064 p1065
    rw [op_free hm283 hn294 hn295 hn296]
    have hn297 := ref149 v1 v0 v2 p1064 p1065
    have hn298 := ref150 v1 v0 v2 p1064 p1065
    have hn299 := ref151 v1 v0 v2 p1064 p1065
    have hn300 := ref152 v1 v0 v2 p1064 p1065
    rw [op_free hn297 hn298 hn299 hn300]
    rw [op_c1 v1 v0 (node (node v2 (node (node v2 (node (node p1064 p1064) p1065)) v2)) p1064)]
  by_cases hm301 : c2 v3 v2
  · obtain ⟨p1069, p1070, p1071, p1072, ea302, eb303⟩ := c2_elim hm301
    have e304 := (ea302).symm
    subst e304
    have e305 := (eb303).symm
    subst e305
    rw [op_c2 p1069 p1070 p1071 p1072 hm270]
    have hn306 := ref153 p1070 p1071 p1069 p1072
    have hn307 := ref154 p1070 p1071 p1069 p1072
    have hn308 := ref155 p1070 p1071 p1069 p1072
    have hn309 := ref156 p1070 p1071 p1069 p1072
    rw [op_free hn306 hn307 hn308 hn309]
    have hn310 := ref157 v0 p1070 p1071 p1069 p1072
    have hn311 := ref158 v0 p1070 p1071 p1069 p1072
    have hn312 := ref159 v0 p1070 p1071 p1069 p1072
    have hn313 := ref160 v0 p1070 p1071 p1069 p1072
    rw [op_free hn310 hn311 hn312 hn313]
    by_cases hm314 : c1 v1 (node (node v0 v0) (node (node (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))) (node p1069 (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))))) p1071))
    · obtain ⟨p1073, p1074, p1075, ea315, eb316⟩ := c1_elim hm314
      have e317 := (ea315).symm
      subst e317
      have e318 := eb316
      subst e318
      rw [op_c1 (node (node v0 v0) (node (node (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))) (node p1069 (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))))) p1071)) p1074 p1075]
      have hn319 := ref161 p1074 v0 p1070 p1071 p1069 p1072 p1075
      have hn320 := ref162 p1074 v0 p1070 p1071 p1069 p1072 p1075
      have hn321 := ref163 p1074 v0 p1070 p1071 p1069 p1072 p1075
      have hn322 := ref164 p1074 v0 p1070 p1071 p1069 p1072 p1075
      rw [op_free hn319 hn320 hn321 hn322]
      have hn323 := ref165 p1074 v0 p1070 p1071 p1069 p1072 p1075
      have hn324 := ref166 p1074 v0 p1070 p1071 p1069 p1072 p1075
      rw [op_c3 p1074 v0 (node (node (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))) (node p1069 (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))))) p1071) p1075 hn323 hn324]
    have hn325 := ref167 v1 v0 p1070 p1071 p1069 p1072
    have hn326 := ref168 v1 v0 p1070 p1071 p1069 p1072
    have hn327 := ref169 v1 v0 p1070 p1071 p1069 p1072
    rw [op_free hm314 hn325 hn326 hn327]
    have hn328 := ref170 v1 v0 p1070 p1071 p1069 p1072
    have hn329 := ref171 v1 v0 p1070 p1071 p1069 p1072
    have hn330 := ref172 v1 v0 p1070 p1071 p1069 p1072
    have hn331 := ref173 v1 v0 p1070 p1071 p1069 p1072
    rw [op_free hn328 hn329 hn330 hn331]
    rw [op_c1 v1 v0 (node (node (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))) (node p1069 (node p1070 (node (node p1071 p1071) (node (node p1069 p1069) (node (node p1070 p1070) p1072)))))) p1071)]
  by_cases hm332 : c3 v3 v2
  · obtain ⟨p1076, p1077, p1078, p1079, ea333, eb334⟩ := c3_elim hm332
    have e335 := (ea333).symm
    subst e335
    have e336 := (eb334).symm
    subst e336
    rw [op_c3 p1076 p1077 p1078 p1079 hm270 hm301]
    have hn337 := ref174 p1077 p1078 p1076 p1079
    have hn338 := ref175 p1077 p1078 p1076 p1079
    have hn339 := ref176 p1077 p1078 p1076 p1079
    have hn340 := ref177 p1077 p1078 p1076 p1079
    rw [op_free hn337 hn338 hn339 hn340]
    have hn341 := ref178 v0 p1077 p1078 p1076 p1079
    have hn342 := ref179 v0 p1077 p1078 p1076 p1079
    have hn343 := ref180 v0 p1077 p1078 p1076 p1079
    have hn344 := ref181 v0 p1077 p1078 p1076 p1079
    rw [op_free hn341 hn342 hn343 hn344]
    by_cases hm345 : c1 v1 (node (node v0 v0) (node (node (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)) (node p1076 (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)))) p1077))
    · obtain ⟨p1080, p1081, p1082, ea346, eb347⟩ := c1_elim hm345
      have e348 := (ea346).symm
      subst e348
      have e349 := eb347
      subst e349
      rw [op_c1 (node (node v0 v0) (node (node (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)) (node p1076 (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)))) p1077)) p1081 p1082]
      have hn350 := ref182 p1081 v0 p1077 p1078 p1076 p1079 p1082
      have hn351 := ref183 p1081 v0 p1077 p1078 p1076 p1079 p1082
      have hn352 := ref184 p1081 v0 p1077 p1078 p1076 p1079 p1082
      have hn353 := ref185 p1081 v0 p1077 p1078 p1076 p1079 p1082
      rw [op_free hn350 hn351 hn352 hn353]
      have hn354 := ref186 p1081 v0 p1077 p1078 p1076 p1079 p1082
      have hn355 := ref187 p1081 v0 p1077 p1078 p1076 p1079 p1082
      rw [op_c3 p1081 v0 (node (node (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)) (node p1076 (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)))) p1077) p1082 hn354 hn355]
    have hn356 := ref188 v1 v0 p1077 p1078 p1076 p1079
    have hn357 := ref189 v1 v0 p1077 p1078 p1076 p1079
    have hn358 := ref190 v1 v0 p1077 p1078 p1076 p1079
    rw [op_free hm345 hn356 hn357 hn358]
    have hn359 := ref191 v1 v0 p1077 p1078 p1076 p1079
    have hn360 := ref192 v1 v0 p1077 p1078 p1076 p1079
    have hn361 := ref193 v1 v0 p1077 p1078 p1076 p1079
    have hn362 := ref194 v1 v0 p1077 p1078 p1076 p1079
    rw [op_free hn359 hn360 hn361 hn362]
    rw [op_c1 v1 v0 (node (node (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)) (node p1076 (node (node (node (node p1077 p1077) p1078) (node (node p1076 p1076) p1079)) (node (node p1077 p1077) p1078)))) p1077)]
  by_cases hm363 : c4 v3 v2
  · obtain ⟨p1083, p1084, ea364, eb365⟩ := c4_elim hm363
    have e366 := (ea364).symm
    subst e366
    have e367 := (eb365).symm
    subst e367
    rw [op_c4 p1083 p1084 hm270 hm301 hm332]
    have hn368 := ref195 p1083 p1084
    have hn369 := ref196 p1083 p1084
    have hn370 := ref197 p1083 p1084
    have hn371 := ref198 p1083 p1084
    rw [op_free hn368 hn369 hn370 hn371]
    have hn372 := ref199 v0 p1083 p1084
    have hn373 := ref200 v0 p1083 p1084
    have hn374 := ref201 v0 p1083 p1084
    have hn375 := ref202 v0 p1083 p1084
    rw [op_free hn372 hn373 hn374 hn375]
    by_cases hm376 : c1 v1 (node (node v0 v0) (node (node (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))) (node p1083 (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))))) (node (node p1083 p1083) p1084)))
    · obtain ⟨p1085, p1086, p1087, ea377, eb378⟩ := c1_elim hm376
      have e379 := (ea377).symm
      subst e379
      have e380 := eb378
      subst e380
      rw [op_c1 (node (node v0 v0) (node (node (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))) (node p1083 (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))))) (node (node p1083 p1083) p1084))) p1086 p1087]
      have hn381 := ref203 p1086 v0 p1083 p1084 p1087
      have hn382 := ref204 p1086 v0 p1083 p1084 p1087
      have hn383 := ref205 p1086 v0 p1083 p1084 p1087
      have hn384 := ref206 p1086 v0 p1083 p1084 p1087
      rw [op_free hn381 hn382 hn383 hn384]
      have hn385 := ref207 p1086 v0 p1083 p1084 p1087
      have hn386 := ref208 p1086 v0 p1083 p1084 p1087
      rw [op_c3 p1086 v0 (node (node (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))) (node p1083 (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))))) (node (node p1083 p1083) p1084)) p1087 hn385 hn386]
    have hn387 := ref209 v1 v0 p1083 p1084
    have hn388 := ref210 v1 v0 p1083 p1084
    have hn389 := ref211 v1 v0 p1083 p1084
    rw [op_free hm376 hn387 hn388 hn389]
    have hn390 := ref212 v1 v0 p1083 p1084
    have hn391 := ref213 v1 v0 p1083 p1084
    have hn392 := ref214 v1 v0 p1083 p1084
    have hn393 := ref215 v1 v0 p1083 p1084
    rw [op_free hn390 hn391 hn392 hn393]
    rw [op_c1 v1 v0 (node (node (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))) (node p1083 (node p1083 (node (node (node (node p1083 p1083) p1084) (node (node p1083 p1083) p1084)) (node (node p1083 p1083) p1084))))) (node (node p1083 p1083) p1084))]
  rw [op_free hm270 hm301 hm332 hm363]
  have hn394 := ref216 v2 v3
  have hn395 := ref217 v2 v3
  have hn396 := ref218 v2 v3
  have hn397 := ref219 v2 v3
  rw [op_free hn394 hn395 hn396 hn397]
  have hn398 := ref220 v0 v2 v3
  have hn399 := ref221 v0 v2 v3
  have hn400 := ref222 v0 v2 v3
  have hn401 := ref223 v0 v2 v3
  rw [op_free hn398 hn399 hn400 hn401]
  by_cases hm402 : c1 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
  · obtain ⟨p1088, p1089, p1090, ea403, eb404⟩ := c1_elim hm402
    have e405 := (ea403).symm
    subst e405
    have e406 := eb404
    subst e406
    rw [op_c1 (node (node v0 v0) (node (node v2 v3) (node v3 v2))) p1089 p1090]
    have hn407 := ref224 p1089 v0 v2 v3 p1090
    have hn408 := ref225 p1089 v0 v2 v3 p1090
    have hn409 := ref226 p1089 v0 v2 v3 p1090
    have hn410 := ref227 p1089 v0 v2 v3 p1090
    rw [op_free hn407 hn408 hn409 hn410]
    have hn411 := ref228 p1089 v0 v2 v3 p1090
    have hn412 := ref229 p1089 v0 v2 v3 p1090
    rw [op_c3 p1089 v0 (node (node v2 v3) (node v3 v2)) p1090 hn411 hn412]
  by_cases hm413 : c2 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
  · obtain ⟨p1091, p1092, p1093, p1094, ea414, eb415⟩ := c2_elim hm413
    have e416 := (ea414).symm
    subst e416
    have e417 := Tr.node.inj eb415
    have e418 := e417.1
    subst e418
    have e419 := Tr.node.inj e417.2
    have e420 := Tr.node.inj e419.1
    have e421 := e420.1
    subst e421
    have e422 := (e420.2).symm
    subst e422
    have e423 := Tr.node.inj e419.2
    have e424 := (e423.1).symm
    subst e424
    have e425 := Tr.node.inj e423.2
    have e426 := (e425.1).symm
    subst e426
    have e427 := e425.2
    subst e427
    rw [op_c2 (node (node v0 v0) (node v0 v0)) (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) hm402]
    have hn428 := ref230 v0
    have hn429 := ref231 v0
    have hn430 := ref232 v0
    have hn431 := ref233 v0
    rw [op_free hn428 hn429 hn430 hn431]
    have hn432 := ref234 v0
    rw [op_c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) v0 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) hn432]
  by_cases hm433 : c3 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
  · obtain ⟨p1095, p1096, p1097, p1098, ea434, eb435⟩ := c3_elim hm433
    have e436 := (ea434).symm
    subst e436
    have e437 := Tr.node.inj eb435
    have e438 := Tr.node.inj e437.1
    have e439 := (e438.1).symm
    subst e439
    have e440 := Tr.node.inj e438.2
    have e441 := Tr.node.inj e440.1
    have e442 := (e441.1).symm
    subst e442
    have e443 := e440.2
    subst e443
    have e444 := Tr.node.inj e437.2
    have e445 := Tr.node.inj e444.1
    have e446 := e445.1
    subst e446
    have e447 := (e445.2).symm
    subst e447
    have e448 := e444.2
    subst e448
    rw [op_c3 v2 v2 (node v2 v2) (node v2 v2) hm402 hm413]
    have hn449 := ref235 v2
    have hn450 := ref236 v2
    have hn451 := ref237 v2
    have hn452 := ref238 v2
    rw [op_free hn449 hn450 hn451 hn452]
    have hn453 := ref239 v2
    have hn454 := ref240 v2
    have hn455 := ref241 v2
    rw [op_c4 v2 (node v2 v2) hn453 hn454 hn455]
  have hn456 := ref242 v1 v0 v2 v3
  rw [op_free hm402 hm413 hm433 hn456]
  have hn457 := ref243 v1 v0 v2 v3
  have hn458 := ref244 v1 v0 v2 v3
  have hn459 := ref245 v1 v0 v2 v3
  have hn460 := ref246 v1 v0 v2 v3
  rw [op_free hn457 hn458 hn459 hn460]
  rw [op_c1 v1 v0 (node (node v2 v3) (node v3 v2))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop (mop v2 v3) (mop v3 v2)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*((z*w)*(w*z))))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f (f (f v1 (f (f v0 v0) (f (f v2 v3) (f v3 v2)))) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A756d9816f6

#print axioms MDLab.TM10.A756d9816f6.model
