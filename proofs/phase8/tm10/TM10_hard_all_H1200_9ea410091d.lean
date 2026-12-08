/-!
# A term model for  x = y*(y*((((x*(z*x))*y)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A9ea410091d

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

theorem ref5 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 v0) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref6 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 v0) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref7 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 v0) v2)) v1) := by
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

theorem ref8 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node (node v0 v0) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3 := by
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

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3 := by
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

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3) := by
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
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3)) (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3)) (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref19 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3)) (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) := by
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) (node (node (node (node v1 (node (node v0 v0) v2)) v1) (node (node v1 (node (node v0 v0) v2)) v1)) v3)) (node (node (node v0 (node (node v1 (node (node v0 v0) v2)) v1)) (node (node v3 v3) v4)) (node v0 (node (node v1 (node (node v0 v0) v2)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref21 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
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

theorem ref22 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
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

theorem ref23 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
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

theorem ref24 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)) := by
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

theorem ref25 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref26 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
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

theorem ref27 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref28 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1))) := by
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

theorem ref29 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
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

theorem ref30 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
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

theorem ref31 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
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

theorem ref32 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) (node (node (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))) (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1)))) (node (node v0 v0) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) (node (node v0 v0) v1)) (node (node v0 v0) (node (node v0 v0) v1))) (node (node v0 v0) (node (node v0 v0) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node v2 (node (node v1 v1) v3)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref34 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref35 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref36 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref37 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref38 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref39 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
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

theorem ref40 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref41 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) := by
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

theorem ref42 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref43 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref44 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref45 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) (node v3 (node v1 (node (node v0 (node (node v1 v1) v2)) v0))) := by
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

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) (node v3 (node v1 (node (node v0 (node (node v1 v1) v2)) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) (node v3 (node v1 (node (node v0 (node (node v1 v1) v2)) v0))) := by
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

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) (node v3 (node v1 (node (node v0 (node (node v1 v1) v2)) v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref51 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1)))) := by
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

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1)))) := by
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
  have e7 := e5.2
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := Tr.node.inj e3.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := e9.2
  subst e12
  have e13 := Tr.node.inj e2.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1)))) := by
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

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1))))) v0 := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref56 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1))))) v0 := by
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
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref57 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) (node v0 (node v2 (node (node v1 (node (node v2 v2) v3)) v1))))) v0 := by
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

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4 := by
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

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4 := by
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

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref67 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref68 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref69 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref70 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4)) (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) := by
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
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref71 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4)) (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref72 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4)) (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) := by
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

theorem ref73 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) v4)) (node (node (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v4 v4) v5)) (node v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3)))))) v0 := by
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

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3)))))) v0 := by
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

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3)))))) v0 := by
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

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3))))) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) v3)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref78 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2) := by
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

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2) := by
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

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2) := by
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
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) := by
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

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) := by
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

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) (node (node (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))) (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3)))))) v2)) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref86 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref87 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) (node v4 (node v2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))))) := by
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

theorem ref89 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) (node v4 (node v2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))))) := by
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

theorem ref90 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) (node v4 (node v2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref91 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) (node v4 (node v2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref92 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref93 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))))) := by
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

theorem ref94 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))))) := by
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

theorem ref95 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))))) := by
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

theorem ref96 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref97 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))))))) v0 := by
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

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))))))) v0 := by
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

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) (node v0 (node v3 (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))))))) v0 := by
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

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4 := by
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

theorem ref105 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4 := by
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

theorem ref106 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref107 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref109 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4) := by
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
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref110 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref111 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref112 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4)) (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) := by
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
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref113 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4)) (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref114 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4)) (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) := by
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

theorem ref115 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) (node (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) v4)) (node (node (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2)))) (node (node v4 v4) v5)) (node v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref116 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0 := by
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

theorem ref117 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref118 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0 := by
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

theorem ref119 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref120 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref122 (v0 v1 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0) := by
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

theorem ref123 (v0 v1 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref124 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0)) (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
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

theorem ref125 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0)) (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref126 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0)) (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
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

theorem ref127 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) v0)) (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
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

theorem ref128 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref129 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref130 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) (node v4 (node v1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))))) := by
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

theorem ref131 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) (node v4 (node v1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))))) := by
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

theorem ref132 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) (node v4 (node v1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref133 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) (node v4 (node v1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref134 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))))) := by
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

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))))) := by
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

theorem ref137 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))))) := by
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

theorem ref138 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref139 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))))))) v0 := by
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

theorem ref140 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))))))) v0 := by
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

theorem ref141 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) (node v0 (node v2 (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))))))) v0 := by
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

theorem ref142 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref143 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref144 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref145 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref146 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2 := by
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

theorem ref147 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2 := by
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

theorem ref148 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref149 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref151 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref152 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) := by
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

theorem ref153 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref154 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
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

theorem ref155 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref156 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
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

theorem ref157 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) v2)) (node (node (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref158 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0 := by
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

theorem ref159 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0 := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref160 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0 := by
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

theorem ref161 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref163 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0) := by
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
  have e14 := Tr.node.inj e13.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref164 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0) := by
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
  have e9 := (e4.2).symm
  subst e9
  have e10 := Tr.node.inj e3.2
  have e11 := Tr.node.inj e10.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref165 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref166 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0)) (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref167 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0)) (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref168 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0)) (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) := by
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

theorem ref169 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) v0)) (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref170 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref172 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node v2 (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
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

theorem ref173 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node v2 (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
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

theorem ref174 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node v2 (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref175 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node v2 (node (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref176 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref177 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) := by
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

theorem ref178 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) := by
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

theorem ref179 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))))) := by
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

theorem ref180 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref181 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))))) v0 := by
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

theorem ref182 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))))) v0 := by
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

theorem ref183 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node v0 (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))))))) v0 := by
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

theorem ref184 (v0 v1 : Tr) : ¬ c1 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref185 (v0 v1 : Tr) : ¬ c2 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref186 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref187 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref188 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref189 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref190 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref191 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref192 (v0 v1 : Tr) : ¬ c1 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref193 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref194 (v0 v1 : Tr) : ¬ c3 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref195 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref196 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref197 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v1)) (node (node v0 v0) v0)) := by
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

theorem ref198 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref199 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2) := by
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

theorem ref200 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref201 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2)) (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) := by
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

theorem ref202 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2)) (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref203 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2)) (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref204 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) (node (node v0 v0) v2)) (node (node (node (node v0 v1) v0) (node (node v2 v2) v3)) (node (node v0 v1) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref205 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref206 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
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

theorem ref207 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref208 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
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

theorem ref209 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref210 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref211 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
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

theorem ref212 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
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

theorem ref213 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref214 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref215 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref216 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref217 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) v1)) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) := by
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

theorem ref218 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref219 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref220 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref221 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref222 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v0 v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref223 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref224 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1))) := by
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

theorem ref225 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1))) := by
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

theorem ref226 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1))) := by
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

theorem ref227 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref228 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1)))) v0 := by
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

theorem ref229 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1)))) v0 := by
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

theorem ref230 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v0 (node (node v1 v2) v1)))) v0 := by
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

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op (op v0 v2) v0)))) v1) v1) := by
  have hn9 := ref1 v0
  have hn10 := ref2 v0
  have hn11 := ref3 v0
  have hn12 := ref4 v0
  rw [op_free hn9 hn10 hn11 hn12]
  by_cases hm13 : c1 v0 v2
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v2 p1015 p1016]
    have hn18 := ref5 p1015 v2 p1016
    have hn19 := ref6 p1015 v2 p1016
    have hn20 := ref7 p1015 v2 p1016
    have hn21 := ref8 p1015 v2 p1016
    rw [op_free hn18 hn19 hn20 hn21]
    by_cases hm22 : c1 v1 (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2))
    · obtain ⟨p1017, p1018, p1019, ea23, eb24⟩ := c1_elim hm22
      have e25 := (ea23).symm
      subst e25
      have e26 := eb24
      subst e26
      rw [op_c1 (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2)) p1018 p1019]
      have hn27 := ref9 v2 p1015 p1016 p1018
      have hn28 := ref10 v2 p1015 p1016 p1018
      have hn29 := ref11 v2 p1015 p1016 p1018
      have hn30 := ref12 v2 p1015 p1016 p1018
      rw [op_free hn27 hn28 hn29 hn30]
      have hn31 := ref13 p1015 v2 p1016 p1018 p1019
      have hn32 := ref14 p1015 v2 p1016 p1018 p1019
      have hn33 := ref15 p1015 v2 p1016 p1018 p1019
      have hn34 := ref16 p1015 v2 p1016 p1018 p1019
      rw [op_free hn31 hn32 hn33 hn34]
      have hn35 := ref17 p1015 v2 p1016 p1018 p1019
      have hn36 := ref18 p1015 v2 p1016 p1018 p1019
      have hn37 := ref19 p1015 v2 p1016 p1018 p1019
      have hn38 := ref20 p1015 v2 p1016 p1018 p1019
      rw [op_free hn35 hn36 hn37 hn38]
      rw [op_c1 (node (node (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2)) (node (node p1018 p1018) p1019)) (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2))) (node (node v2 (node (node p1015 p1015) p1016)) v2) p1018]
    by_cases hm39 : c2 v1 (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2))
    · obtain ⟨p1020, p1021, p1022, p1023, ea40, eb41⟩ := c2_elim hm39
      have e42 := (ea40).symm
      subst e42
      have e43 := Tr.node.inj eb41
      have e44 := e43.1
      subst e44
      have e45 := Tr.node.inj e43.2
      have e46 := Tr.node.inj e45.1
      have e47 := e46.1
      subst e47
      have e48 := e46.2
      subst e48
      have e49 := Tr.node.inj e45.2
      have e50 := Tr.node.inj e49.1
      have e51 := e50.1
      subst e51
      have e52 := (e49.2).symm
      subst e52
      rw [op_c2 p1015 p1015 (node (node p1015 p1015) (node (node p1015 p1015) p1023)) p1023 hm22]
      have hn53 := ref21 p1015 p1023
      have hn54 := ref22 p1015 p1023
      have hn55 := ref23 p1015 p1023
      have hn56 := ref24 p1015 p1023
      rw [op_free hn53 hn54 hn55 hn56]
      have hn57 := ref25 p1015 p1023
      have hn58 := ref26 p1015 p1023
      have hn59 := ref27 p1015 p1023
      have hn60 := ref28 p1015 p1023
      rw [op_free hn57 hn58 hn59 hn60]
      have hn61 := ref29 p1015 p1023
      have hn62 := ref30 p1015 p1023
      have hn63 := ref31 p1015 p1023
      have hn64 := ref32 p1015 p1023
      rw [op_free hn61 hn62 hn63 hn64]
      rw [op_c1 (node p1015 (node p1015 (node (node (node (node p1015 p1015) (node (node p1015 p1015) p1023)) (node (node p1015 p1015) (node (node p1015 p1015) p1023))) (node (node p1015 p1015) (node (node p1015 p1015) p1023))))) (node (node (node (node p1015 p1015) (node (node p1015 p1015) p1023)) (node (node p1015 p1015) (node (node p1015 p1015) p1023))) (node (node p1015 p1015) (node (node p1015 p1015) p1023))) (node (node p1015 p1015) (node (node p1015 p1015) p1023))]
    have hn65 := ref33 v1 p1015 v2 p1016
    by_cases hm66 : c4 v1 (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2))
    · obtain ⟨p1024, p1025, ea67, eb68⟩ := c4_elim hm66
      have e69 := (ea67).symm
      subst e69
      have e70 := Tr.node.inj eb68
      have e71 := e70.1
      subst e71
      have e72 := Tr.node.inj e70.2
      have e73 := Tr.node.inj e72.1
      have e74 := (e73.1).symm
      subst e74
      have e75 := Tr.node.inj e73.2
      have e76 := e75.2
      subst e76
      rw [op_c4 p1015 p1016 hm22 hm39 hn65]
      have hn77 := ref34 p1015 p1016
      have hn78 := ref35 p1015 p1016
      have hn79 := ref36 p1015 p1016
      have hn80 := ref37 p1015 p1016
      rw [op_free hn77 hn78 hn79 hn80]
      have hn81 := ref38 p1015 p1016
      have hn82 := ref39 p1015 p1016
      have hn83 := ref40 p1015 p1016
      have hn84 := ref41 p1015 p1016
      rw [op_free hn81 hn82 hn83 hn84]
      have hn85 := ref42 p1015 p1016
      have hn86 := ref43 p1015 p1016
      have hn87 := ref44 p1015 p1016
      have hn88 := ref45 p1015 p1016
      rw [op_free hn85 hn86 hn87 hn88]
      rw [op_c1 (node p1015 (node p1015 (node (node (node (node p1015 p1015) p1016) (node (node p1015 p1015) p1016)) (node (node p1015 p1015) p1016)))) (node (node (node (node p1015 p1015) p1016) (node (node p1015 p1015) p1016)) (node (node p1015 p1015) p1016)) (node (node p1015 p1015) p1016)]
    rw [op_free hm22 hm39 hn65 hm66]
    have hn89 := ref46 v2 p1015 p1016 v1
    have hn90 := ref47 v2 p1015 p1016 v1
    have hn91 := ref48 v2 p1015 p1016 v1
    have hn92 := ref49 v2 p1015 p1016 v1
    rw [op_free hn89 hn90 hn91 hn92]
    have hn93 := ref50 v1 v2 p1015 p1016
    have hn94 := ref51 v1 v2 p1015 p1016
    have hn95 := ref52 v1 v2 p1015 p1016
    have hn96 := ref53 v1 v2 p1015 p1016
    rw [op_free hn93 hn94 hn95 hn96]
    have hn97 := ref54 v1 v2 p1015 p1016
    have hn98 := ref55 v1 v2 p1015 p1016
    have hn99 := ref56 v1 v2 p1015 p1016
    have hn100 := ref57 v1 v2 p1015 p1016
    rw [op_free hn97 hn98 hn99 hn100]
    rw [op_c1 v1 (node (node v2 (node (node p1015 p1015) p1016)) v2) (node v1 (node p1015 (node (node v2 (node (node p1015 p1015) p1016)) v2)))]
  by_cases hm101 : c2 v0 v2
  · obtain ⟨p1026, p1027, p1028, p1029, ea102, eb103⟩ := c2_elim hm101
    have e104 := (ea102).symm
    subst e104
    have e105 := (eb103).symm
    subst e105
    rw [op_c2 p1026 p1027 p1028 p1029 hm13]
    have hn106 := ref58 p1028 p1026 p1027 p1029
    have hn107 := ref59 p1028 p1026 p1027 p1029
    have hn108 := ref60 p1028 p1026 p1027 p1029
    have hn109 := ref61 p1028 p1026 p1027 p1029
    rw [op_free hn106 hn107 hn108 hn109]
    by_cases hm110 : c1 v1 (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))))
    · obtain ⟨p1030, p1031, p1032, ea111, eb112⟩ := c1_elim hm110
      have e113 := (ea111).symm
      subst e113
      have e114 := eb112
      subst e114
      rw [op_c1 (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029)))))) p1031 p1032]
      have hn115 := ref62 p1026 p1027 p1028 p1029 p1031
      have hn116 := ref63 p1026 p1027 p1028 p1029 p1031
      have hn117 := ref64 p1026 p1027 p1028 p1029 p1031
      have hn118 := ref65 p1026 p1027 p1028 p1029 p1031
      rw [op_free hn115 hn116 hn117 hn118]
      have hn119 := ref66 p1028 p1026 p1027 p1029 p1031 p1032
      have hn120 := ref67 p1028 p1026 p1027 p1029 p1031 p1032
      have hn121 := ref68 p1028 p1026 p1027 p1029 p1031 p1032
      have hn122 := ref69 p1028 p1026 p1027 p1029 p1031 p1032
      rw [op_free hn119 hn120 hn121 hn122]
      have hn123 := ref70 p1028 p1026 p1027 p1029 p1031 p1032
      have hn124 := ref71 p1028 p1026 p1027 p1029 p1031 p1032
      have hn125 := ref72 p1028 p1026 p1027 p1029 p1031 p1032
      have hn126 := ref73 p1028 p1026 p1027 p1029 p1031 p1032
      rw [op_free hn123 hn124 hn125 hn126]
      rw [op_c1 (node (node (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029)))))) (node (node p1031 p1031) p1032)) (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))))) (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))) p1031]
    by_cases hm127 : c2 v1 (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))))
    · obtain ⟨p1033, p1034, p1035, p1036, ea128, eb129⟩ := c2_elim hm127
      have e130 := (ea128).symm
      subst e130
      have e131 := Tr.node.inj eb129
      have e132 := e131.1
      subst e132
      have e133 := Tr.node.inj e131.2
      have e134 := (e133.1).symm
      subst e134
      have e135 := Tr.node.inj e133.2
      have e136 := (e135.1).symm
      subst e136
      have e137 := Tr.node.inj e135.2
      have e138 := e137.2
      subst e138
      rw [op_c2 p1033 p1028 p1035 (node (node (node p1035 p1035) (node p1035 p1035)) (node (node (node p1033 p1033) (node p1033 p1033)) p1029)) hm110]
      have hn139 := ref74 p1035 p1033 p1028 p1029
      have hn140 := ref75 p1035 p1033 p1028 p1029
      have hn141 := ref76 p1035 p1033 p1028 p1029
      have hn142 := ref77 p1035 p1033 p1028 p1029
      rw [op_free hn139 hn140 hn141 hn142]
      have hn143 := ref78 p1033 p1028 p1035 p1029
      have hn144 := ref79 p1033 p1028 p1035 p1029
      have hn145 := ref80 p1033 p1028 p1035 p1029
      have hn146 := ref81 p1033 p1028 p1035 p1029
      rw [op_free hn143 hn144 hn145 hn146]
      have hn147 := ref82 p1033 p1028 p1035 p1029
      have hn148 := ref83 p1033 p1028 p1035 p1029
      have hn149 := ref84 p1033 p1028 p1035 p1029
      have hn150 := ref85 p1033 p1028 p1035 p1029
      rw [op_free hn147 hn148 hn149 hn150]
      rw [op_c1 (node p1033 (node p1028 (node (node p1035 p1035) (node (node p1033 p1033) (node (node p1028 p1028) (node (node (node p1035 p1035) (node p1035 p1035)) (node (node (node p1033 p1033) (node p1033 p1033)) p1029))))))) (node (node p1035 p1035) (node (node p1033 p1033) (node (node p1028 p1028) (node (node (node p1035 p1035) (node p1035 p1035)) (node (node (node p1033 p1033) (node p1033 p1033)) p1029))))) p1035]
    have hn151 := ref86 v1 p1028 p1026 p1027 p1029
    have hn152 := ref87 v1 p1028 p1026 p1027 p1029
    rw [op_free hm110 hm127 hn151 hn152]
    have hn153 := ref88 p1026 p1027 p1028 p1029 v1
    have hn154 := ref89 p1026 p1027 p1028 p1029 v1
    have hn155 := ref90 p1026 p1027 p1028 p1029 v1
    have hn156 := ref91 p1026 p1027 p1028 p1029 v1
    rw [op_free hn153 hn154 hn155 hn156]
    have hn157 := ref92 v1 p1026 p1027 p1028 p1029
    have hn158 := ref93 v1 p1026 p1027 p1028 p1029
    have hn159 := ref94 v1 p1026 p1027 p1028 p1029
    have hn160 := ref95 v1 p1026 p1027 p1028 p1029
    rw [op_free hn157 hn158 hn159 hn160]
    have hn161 := ref96 v1 p1026 p1027 p1028 p1029
    have hn162 := ref97 v1 p1026 p1027 p1028 p1029
    have hn163 := ref98 v1 p1026 p1027 p1028 p1029
    have hn164 := ref99 v1 p1026 p1027 p1028 p1029
    rw [op_free hn161 hn162 hn163 hn164]
    rw [op_c1 v1 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029))))) (node v1 (node p1028 (node p1026 (node p1027 (node (node p1028 p1028) (node (node p1026 p1026) (node (node p1027 p1027) p1029)))))))]
  by_cases hm165 : c3 v0 v2
  · obtain ⟨p1037, p1038, p1039, p1040, ea166, eb167⟩ := c3_elim hm165
    have e168 := (ea166).symm
    subst e168
    have e169 := (eb167).symm
    subst e169
    rw [op_c3 p1037 p1038 p1039 p1040 hm13 hm101]
    have hn170 := ref100 p1038 p1037 p1039 p1040
    have hn171 := ref101 p1038 p1037 p1039 p1040
    have hn172 := ref102 p1038 p1037 p1039 p1040
    have hn173 := ref103 p1038 p1037 p1039 p1040
    rw [op_free hn170 hn171 hn172 hn173]
    by_cases hm174 : c1 v1 (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039))))
    · obtain ⟨p1041, p1042, p1043, ea175, eb176⟩ := c1_elim hm174
      have e177 := (ea175).symm
      subst e177
      have e178 := eb176
      subst e178
      rw [op_c1 (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039)))) p1042 p1043]
      have hn179 := ref104 p1037 p1038 p1039 p1040 p1042
      have hn180 := ref105 p1037 p1038 p1039 p1040 p1042
      have hn181 := ref106 p1037 p1038 p1039 p1040 p1042
      have hn182 := ref107 p1037 p1038 p1039 p1040 p1042
      rw [op_free hn179 hn180 hn181 hn182]
      have hn183 := ref108 p1038 p1037 p1039 p1040 p1042 p1043
      have hn184 := ref109 p1038 p1037 p1039 p1040 p1042 p1043
      have hn185 := ref110 p1038 p1037 p1039 p1040 p1042 p1043
      have hn186 := ref111 p1038 p1037 p1039 p1040 p1042 p1043
      rw [op_free hn183 hn184 hn185 hn186]
      have hn187 := ref112 p1038 p1037 p1039 p1040 p1042 p1043
      have hn188 := ref113 p1038 p1037 p1039 p1040 p1042 p1043
      have hn189 := ref114 p1038 p1037 p1039 p1040 p1042 p1043
      have hn190 := ref115 p1038 p1037 p1039 p1040 p1042 p1043
      rw [op_free hn187 hn188 hn189 hn190]
      rw [op_c1 (node (node (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039)))) (node (node p1042 p1042) p1043)) (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039))))) (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039))) p1042]
    by_cases hm191 : c2 v1 (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039))))
    · obtain ⟨p1044, p1045, p1046, p1047, ea192, eb193⟩ := c2_elim hm191
      have e194 := (ea192).symm
      subst e194
      have e195 := Tr.node.inj eb193
      have e196 := e195.1
      subst e196
      have e197 := Tr.node.inj e195.2
      have e198 := (e197.1).symm
      subst e198
      have e199 := Tr.node.inj e197.2
      have e200 := Tr.node.inj e199.1
      have e201 := e200.1
      subst e201
      have e202 := Tr.node.inj e200.2
      have e203 := Tr.node.inj e202.1
      have e204 := e203.1
      subst e204
      have e205 := (e202.2).symm
      subst e205
      have e206 := Tr.node.inj e199.2
      have e207 := e206.2
      subst e207
      rw [op_c2 (node (node (node p1046 p1046) (node p1046 p1046)) p1039) (node p1046 p1046) p1046 p1039 hm174]
      have hn208 := ref116 p1046 p1039
      have hn209 := ref117 p1046 p1039
      have hn210 := ref118 p1046 p1039
      have hn211 := ref119 p1046 p1039
      rw [op_free hn208 hn209 hn210 hn211]
      have hn212 := ref120 p1046 p1039
      have hn213 := ref121 p1046 p1039
      have hn214 := ref122 p1046 p1039
      have hn215 := ref123 p1046 p1039
      rw [op_free hn212 hn213 hn214 hn215]
      have hn216 := ref124 p1046 p1039
      have hn217 := ref125 p1046 p1039
      have hn218 := ref126 p1046 p1039
      have hn219 := ref127 p1046 p1039
      rw [op_free hn216 hn217 hn218 hn219]
      rw [op_c1 (node (node (node (node p1046 p1046) (node p1046 p1046)) p1039) (node (node p1046 p1046) (node (node p1046 p1046) (node (node (node (node (node p1046 p1046) (node p1046 p1046)) p1039) (node (node (node p1046 p1046) (node p1046 p1046)) p1039)) (node (node (node p1046 p1046) (node p1046 p1046)) p1039))))) (node (node p1046 p1046) (node (node (node (node (node p1046 p1046) (node p1046 p1046)) p1039) (node (node (node p1046 p1046) (node p1046 p1046)) p1039)) (node (node (node p1046 p1046) (node p1046 p1046)) p1039))) p1046]
    have hn220 := ref128 v1 p1038 p1037 p1039 p1040
    have hn221 := ref129 v1 p1038 p1037 p1039 p1040
    rw [op_free hm174 hm191 hn220 hn221]
    have hn222 := ref130 p1037 p1038 p1039 p1040 v1
    have hn223 := ref131 p1037 p1038 p1039 p1040 v1
    have hn224 := ref132 p1037 p1038 p1039 p1040 v1
    have hn225 := ref133 p1037 p1038 p1039 p1040 v1
    rw [op_free hn222 hn223 hn224 hn225]
    have hn226 := ref134 v1 p1037 p1038 p1039 p1040
    have hn227 := ref135 v1 p1037 p1038 p1039 p1040
    have hn228 := ref136 v1 p1037 p1038 p1039 p1040
    have hn229 := ref137 v1 p1037 p1038 p1039 p1040
    rw [op_free hn226 hn227 hn228 hn229]
    have hn230 := ref138 v1 p1037 p1038 p1039 p1040
    have hn231 := ref139 v1 p1037 p1038 p1039 p1040
    have hn232 := ref140 v1 p1037 p1038 p1039 p1040
    have hn233 := ref141 v1 p1037 p1038 p1039 p1040
    rw [op_free hn230 hn231 hn232 hn233]
    rw [op_c1 v1 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039))) (node v1 (node p1038 (node p1037 (node (node (node (node p1038 p1038) p1039) (node (node p1037 p1037) p1040)) (node (node p1038 p1038) p1039)))))]
  by_cases hm234 : c4 v0 v2
  · obtain ⟨p1048, p1049, ea235, eb236⟩ := c4_elim hm234
    have e237 := (ea235).symm
    subst e237
    have e238 := (eb236).symm
    subst e238
    rw [op_c4 p1048 p1049 hm13 hm101 hm165]
    have hn239 := ref142 p1048 p1049
    have hn240 := ref143 p1048 p1049
    have hn241 := ref144 p1048 p1049
    have hn242 := ref145 p1048 p1049
    rw [op_free hn239 hn240 hn241 hn242]
    by_cases hm243 : c1 v1 (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049)))))
    · obtain ⟨p1050, p1051, p1052, ea244, eb245⟩ := c1_elim hm243
      have e246 := (ea244).symm
      subst e246
      have e247 := eb245
      subst e247
      rw [op_c1 (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049))))) p1051 p1052]
      have hn248 := ref146 p1048 p1049 p1051
      have hn249 := ref147 p1048 p1049 p1051
      have hn250 := ref148 p1048 p1049 p1051
      have hn251 := ref149 p1048 p1049 p1051
      rw [op_free hn248 hn249 hn250 hn251]
      have hn252 := ref150 p1048 p1049 p1051 p1052
      have hn253 := ref151 p1048 p1049 p1051 p1052
      have hn254 := ref152 p1048 p1049 p1051 p1052
      have hn255 := ref153 p1048 p1049 p1051 p1052
      rw [op_free hn252 hn253 hn254 hn255]
      have hn256 := ref154 p1048 p1049 p1051 p1052
      have hn257 := ref155 p1048 p1049 p1051 p1052
      have hn258 := ref156 p1048 p1049 p1051 p1052
      have hn259 := ref157 p1048 p1049 p1051 p1052
      rw [op_free hn256 hn257 hn258 hn259]
      rw [op_c1 (node (node (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049))))) (node (node p1051 p1051) p1052)) (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049)))))) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049)))) p1051]
    by_cases hm260 : c2 v1 (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049)))))
    · obtain ⟨p1053, p1054, p1055, p1056, ea261, eb262⟩ := c2_elim hm260
      have e263 := (ea261).symm
      subst e263
      have e264 := Tr.node.inj eb262
      have e265 := e264.1
      subst e265
      have e266 := Tr.node.inj e264.2
      have e267 := (e266.1).symm
      subst e267
      have e268 := Tr.node.inj e266.2
      have e269 := Tr.node.inj e268.1
      have e270 := (e269.1).symm
      subst e270
      have e271 := Tr.node.inj e268.2
      have e272 := e271.2
      subst e272
      rw [op_c2 p1053 (node (node (node p1053 p1053) (node p1053 p1053)) p1049) p1053 (node (node (node p1053 p1053) (node p1053 p1053)) p1049) hm243]
      have hn273 := ref158 p1053 p1049
      have hn274 := ref159 p1053 p1049
      have hn275 := ref160 p1053 p1049
      have hn276 := ref161 p1053 p1049
      rw [op_free hn273 hn274 hn275 hn276]
      have hn277 := ref162 p1053 p1049
      have hn278 := ref163 p1053 p1049
      have hn279 := ref164 p1053 p1049
      have hn280 := ref165 p1053 p1049
      rw [op_free hn277 hn278 hn279 hn280]
      have hn281 := ref166 p1053 p1049
      have hn282 := ref167 p1053 p1049
      have hn283 := ref168 p1053 p1049
      have hn284 := ref169 p1053 p1049
      rw [op_free hn281 hn282 hn283 hn284]
      rw [op_c1 (node p1053 (node (node (node (node p1053 p1053) (node p1053 p1053)) p1049) (node (node p1053 p1053) (node (node p1053 p1053) (node (node (node (node (node p1053 p1053) (node p1053 p1053)) p1049) (node (node (node p1053 p1053) (node p1053 p1053)) p1049)) (node (node (node p1053 p1053) (node p1053 p1053)) p1049)))))) (node (node p1053 p1053) (node (node p1053 p1053) (node (node (node (node (node p1053 p1053) (node p1053 p1053)) p1049) (node (node (node p1053 p1053) (node p1053 p1053)) p1049)) (node (node (node p1053 p1053) (node p1053 p1053)) p1049)))) p1053]
    have hn285 := ref170 v1 p1048 p1049
    have hn286 := ref171 v1 p1048 p1049
    rw [op_free hm243 hm260 hn285 hn286]
    have hn287 := ref172 p1048 p1049 v1
    have hn288 := ref173 p1048 p1049 v1
    have hn289 := ref174 p1048 p1049 v1
    have hn290 := ref175 p1048 p1049 v1
    rw [op_free hn287 hn288 hn289 hn290]
    have hn291 := ref176 v1 p1048 p1049
    have hn292 := ref177 v1 p1048 p1049
    have hn293 := ref178 v1 p1048 p1049
    have hn294 := ref179 v1 p1048 p1049
    rw [op_free hn291 hn292 hn293 hn294]
    have hn295 := ref180 v1 p1048 p1049
    have hn296 := ref181 v1 p1048 p1049
    have hn297 := ref182 v1 p1048 p1049
    have hn298 := ref183 v1 p1048 p1049
    rw [op_free hn295 hn296 hn297 hn298]
    rw [op_c1 v1 (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049)))) (node v1 (node (node (node p1048 p1048) p1049) (node p1048 (node p1048 (node (node (node (node p1048 p1048) p1049) (node (node p1048 p1048) p1049)) (node (node p1048 p1048) p1049))))))]
  rw [op_free hm13 hm101 hm165 hm234]
  have hn299 := ref184 v0 v2
  have hn300 := ref185 v0 v2
  have hn301 := ref186 v0 v2
  have hn302 := ref187 v0 v2
  rw [op_free hn299 hn300 hn301 hn302]
  by_cases hm303 : c1 v1 (node (node v0 v2) v0)
  · obtain ⟨p1057, p1058, p1059, ea304, eb305⟩ := c1_elim hm303
    have e306 := (ea304).symm
    subst e306
    have e307 := eb305
    subst e307
    rw [op_c1 (node (node v0 v2) v0) p1058 p1059]
    have hn308 := ref188 v0 p1058
    have hn309 := ref189 v0 p1058
    have hn310 := ref190 v0 p1058
    have hn311 := ref191 v0 p1058
    rw [op_free hn308 hn309 hn310 hn311]
    by_cases hm312 : c1 (node (node (node (node v0 v2) v0) (node (node p1058 p1058) p1059)) (node (node v0 v2) v0)) (node (node v0 v0) p1058)
    · obtain ⟨p1060, p1061, p1062, ea313, eb314⟩ := c1_elim hm312
      have e315 := Tr.node.inj ea313
      have e316 := Tr.node.inj e315.1
      have e317 := e316.1
      subst e317
      have e318 := Tr.node.inj e316.2
      have e319 := Tr.node.inj e318.1
      have e320 := e319.1
      subst e320
      have e321 := e318.2
      subst e321
      have e322 := Tr.node.inj eb314
      have e323 := Tr.node.inj e322.1
      have e324 := e323.2
      subst e324
      have e325 := (e322.2).symm
      subst e325
      rw [op_c1 (node (node v0 v0) v0) v0 p1059]
      have hn326 := ref192 v0 p1059
      have hn327 := ref193 v0 p1059
      have hn328 := ref194 v0 p1059
      have hn329 := ref195 v0 p1059
      rw [op_free hn326 hn327 hn328 hn329]
      have hn330 := ref196 v0 p1059
      have hn331 := ref197 v0 p1059
      rw [op_c3 v0 v0 v0 p1059 hn330 hn331]
    have hn332 := ref198 v0 v2 p1058 p1059
    have hn333 := ref199 v0 v2 p1058 p1059
    have hn334 := ref200 v0 v2 p1058 p1059
    rw [op_free hm312 hn332 hn333 hn334]
    have hn335 := ref201 v0 v2 p1058 p1059
    have hn336 := ref202 v0 v2 p1058 p1059
    have hn337 := ref203 v0 v2 p1058 p1059
    have hn338 := ref204 v0 v2 p1058 p1059
    rw [op_free hn335 hn336 hn337 hn338]
    rw [op_c1 (node (node (node (node v0 v2) v0) (node (node p1058 p1058) p1059)) (node (node v0 v2) v0)) v0 p1058]
  have hn339 := ref205 v1 v0 v2
  by_cases hm340 : c3 v1 (node (node v0 v2) v0)
  · obtain ⟨p1063, p1064, p1065, p1066, ea341, eb342⟩ := c3_elim hm340
    have e343 := (ea341).symm
    subst e343
    have e344 := Tr.node.inj eb342
    have e345 := Tr.node.inj e344.1
    have e346 := (e345.1).symm
    subst e346
    have e347 := (e345.2).symm
    subst e347
    rw [op_c3 p1063 p1064 p1065 p1066 hm303 hn339]
    have hn348 := ref206 p1064 p1065
    have hn349 := ref207 p1064 p1065
    have hn350 := ref208 p1064 p1065
    have hn351 := ref209 p1064 p1065
    rw [op_free hn348 hn349 hn350 hn351]
    have hn352 := ref210 p1063 p1064 p1065 p1066
    have hn353 := ref211 p1063 p1064 p1065 p1066
    have hn354 := ref212 p1063 p1064 p1065 p1066
    have hn355 := ref213 p1063 p1064 p1065 p1066
    rw [op_free hn352 hn353 hn354 hn355]
    have hn356 := ref214 p1063 p1064 p1065 p1066
    have hn357 := ref215 p1063 p1064 p1065 p1066
    have hn358 := ref216 p1063 p1064 p1065 p1066
    have hn359 := ref217 p1063 p1064 p1065 p1066
    rw [op_free hn356 hn357 hn358 hn359]
    rw [op_c1 (node p1063 (node (node (node (node p1064 p1064) p1065) (node (node p1063 p1063) p1066)) (node (node p1064 p1064) p1065))) (node (node p1064 p1064) p1065) p1064]
  have hn360 := ref218 v1 v0 v2
  rw [op_free hm303 hn339 hm340 hn360]
  have hn361 := ref219 v0 v1 v2
  have hn362 := ref220 v0 v1 v2
  have hn363 := ref221 v0 v1 v2
  have hn364 := ref222 v0 v1 v2
  rw [op_free hn361 hn362 hn363 hn364]
  have hn365 := ref223 v1 v0 v2
  have hn366 := ref224 v1 v0 v2
  have hn367 := ref225 v1 v0 v2
  have hn368 := ref226 v1 v0 v2
  rw [op_free hn365 hn366 hn367 hn368]
  have hn369 := ref227 v1 v0 v2
  have hn370 := ref228 v1 v0 v2
  have hn371 := ref229 v1 v0 v2
  have hn372 := ref230 v1 v0 v2
  rw [op_free hn369 hn370 hn371 hn372]
  rw [op_c1 v1 v0 (node v1 (node (node v0 v2) v0))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v1 (mop (mop v0 v2) v0)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*((((x*(z*x))*y)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f v1 (f (f (f (f v0 (f v2 v0)) v1) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A9ea410091d

#print axioms MDLab.TM10.A9ea410091d.model
