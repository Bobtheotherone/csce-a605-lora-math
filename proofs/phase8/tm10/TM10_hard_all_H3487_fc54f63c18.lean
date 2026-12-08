/-!
# A term model for  x = y*(y*(((z*x)*(x*x))*y))  (4 rules; mode nf; mirror image)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Afc54f63c18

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

theorem ref5 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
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

theorem ref6 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref7 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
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

theorem ref8 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) (node (node v0 (node (node v1 v1) v2)) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref10 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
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

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2))) (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2))) (node (node (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) (node (node v0 v0) v4)) (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) v0 := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 (node (node v2 v2) v3)) v1) (node (node v1 (node (node v2 v2) v3)) v1)) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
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

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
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

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3)))))) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref26 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref27 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref28 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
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

theorem ref29 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref30 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3))) (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref31 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3))) (node (node (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) (node (node v0 v0) v5)) (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref32 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref33 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) v0 := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref38 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4))))) (node v1 (node v2 (node (node v3 v3) (node (node v1 v1) (node (node v2 v2) v4)))))) v3)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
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

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref44 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref45 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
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

theorem ref46 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref47 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref48 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) (node (node v0 v0) v5)) (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) v0 := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3))) (node v1 (node (node (node (node v2 v2) v3) (node (node v1 v1) v4)) (node (node v2 v2) v3)))) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref56 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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

theorem ref57 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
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

theorem ref58 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref59 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref62 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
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

theorem ref63 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref64 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)))) (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref65 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)))) (node (node (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))))))

theorem ref66 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))))

theorem ref67 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref68 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref69 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref70 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))))

theorem ref71 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) v0 := by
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref72 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) (node (node v1 v1) v2))) v0 := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref73 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref75 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref76 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref78 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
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

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2)))) (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2)))) (node (node (node (node v1 v1) (node v1 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v1 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref83 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref84 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref85 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref86 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2))))) := by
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref87 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2)))))) (node v1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node v1 v1) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref88 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v1 v2)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref90 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v1 v2))) v0 := by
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

theorem ref91 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v1 v2))) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref92 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v1 v2))) v0 := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v1 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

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

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 (op (op v0 v0) (op v0 v2))) v1) v1) := by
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
    have hn18 := ref5 v2 p1015 p1016
    have hn19 := ref6 v2 p1015 p1016
    have hn20 := ref7 v2 p1015 p1016
    have hn21 := ref8 v2 p1015 p1016
    rw [op_free hn18 hn19 hn20 hn21]
    by_cases hm22 : c1 v1 (node (node (node (node v2 (node (node p1015 p1015) p1016)) v2) (node (node v2 (node (node p1015 p1015) p1016)) v2)) p1015)
    · obtain ⟨p1017, p1018, p1019, ea23, eb24⟩ := c1_elim hm22
      have e25 := (ea23).symm
      subst e25
      have e26 := eb24
      subst e26
      rw [op_c1 (node (node (node (node v2 (node (node p1015 p1015) p1016)) v2) (node (node v2 (node (node p1015 p1015) p1016)) v2)) p1015) p1018 p1019]
      have hn27 := ref9 p1018 v2 p1015 p1016 p1019
      have hn28 := ref10 p1018 v2 p1015 p1016 p1019
      have hn29 := ref11 p1018 v2 p1015 p1016 p1019
      have hn30 := ref12 p1018 v2 p1015 p1016 p1019
      rw [op_free hn27 hn28 hn29 hn30]
      have hn31 := ref13 p1018 v2 p1015 p1016 p1019
      have hn32 := ref14 p1018 v2 p1015 p1016 p1019
      rw [op_c3 p1018 (node (node v2 (node (node p1015 p1015) p1016)) v2) p1015 p1019 hn31 hn32]
    have hn33 := ref15 v1 v2 p1015 p1016
    have hn34 := ref16 v1 v2 p1015 p1016
    have hn35 := ref17 v1 v2 p1015 p1016
    rw [op_free hm22 hn33 hn34 hn35]
    have hn36 := ref18 v1 v2 p1015 p1016
    have hn37 := ref19 v1 v2 p1015 p1016
    have hn38 := ref20 v1 v2 p1015 p1016
    have hn39 := ref21 v1 v2 p1015 p1016
    rw [op_free hn36 hn37 hn38 hn39]
    rw [op_c1 v1 (node (node v2 (node (node p1015 p1015) p1016)) v2) p1015]
  by_cases hm40 : c2 v0 v2
  · obtain ⟨p1020, p1021, p1022, p1023, ea41, eb42⟩ := c2_elim hm40
    have e43 := (ea41).symm
    subst e43
    have e44 := (eb42).symm
    subst e44
    rw [op_c2 p1020 p1021 p1022 p1023 hm13]
    have hn45 := ref22 p1020 p1021 p1022 p1023
    have hn46 := ref23 p1020 p1021 p1022 p1023
    have hn47 := ref24 p1020 p1021 p1022 p1023
    have hn48 := ref25 p1020 p1021 p1022 p1023
    rw [op_free hn45 hn46 hn47 hn48]
    by_cases hm49 : c1 v1 (node (node (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023))))) (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023)))))) p1022)
    · obtain ⟨p1024, p1025, p1026, ea50, eb51⟩ := c1_elim hm49
      have e52 := (ea50).symm
      subst e52
      have e53 := eb51
      subst e53
      rw [op_c1 (node (node (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023))))) (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023)))))) p1022) p1025 p1026]
      have hn54 := ref26 p1025 p1020 p1021 p1022 p1023 p1026
      have hn55 := ref27 p1025 p1020 p1021 p1022 p1023 p1026
      have hn56 := ref28 p1025 p1020 p1021 p1022 p1023 p1026
      have hn57 := ref29 p1025 p1020 p1021 p1022 p1023 p1026
      rw [op_free hn54 hn55 hn56 hn57]
      have hn58 := ref30 p1025 p1020 p1021 p1022 p1023 p1026
      have hn59 := ref31 p1025 p1020 p1021 p1022 p1023 p1026
      rw [op_c3 p1025 (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023))))) p1022 p1026 hn58 hn59]
    have hn60 := ref32 v1 p1020 p1021 p1022 p1023
    have hn61 := ref33 v1 p1020 p1021 p1022 p1023
    have hn62 := ref34 v1 p1020 p1021 p1022 p1023
    rw [op_free hm49 hn60 hn61 hn62]
    have hn63 := ref35 v1 p1020 p1021 p1022 p1023
    have hn64 := ref36 v1 p1020 p1021 p1022 p1023
    have hn65 := ref37 v1 p1020 p1021 p1022 p1023
    have hn66 := ref38 v1 p1020 p1021 p1022 p1023
    rw [op_free hn63 hn64 hn65 hn66]
    rw [op_c1 v1 (node p1020 (node p1021 (node (node p1022 p1022) (node (node p1020 p1020) (node (node p1021 p1021) p1023))))) p1022]
  by_cases hm67 : c3 v0 v2
  · obtain ⟨p1027, p1028, p1029, p1030, ea68, eb69⟩ := c3_elim hm67
    have e70 := (ea68).symm
    subst e70
    have e71 := (eb69).symm
    subst e71
    rw [op_c3 p1027 p1028 p1029 p1030 hm13 hm40]
    have hn72 := ref39 p1027 p1028 p1029 p1030
    have hn73 := ref40 p1027 p1028 p1029 p1030
    have hn74 := ref41 p1027 p1028 p1029 p1030
    have hn75 := ref42 p1027 p1028 p1029 p1030
    rw [op_free hn72 hn73 hn74 hn75]
    by_cases hm76 : c1 v1 (node (node (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029))) (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029)))) p1028)
    · obtain ⟨p1031, p1032, p1033, ea77, eb78⟩ := c1_elim hm76
      have e79 := (ea77).symm
      subst e79
      have e80 := eb78
      subst e80
      rw [op_c1 (node (node (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029))) (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029)))) p1028) p1032 p1033]
      have hn81 := ref43 p1032 p1027 p1028 p1029 p1030 p1033
      have hn82 := ref44 p1032 p1027 p1028 p1029 p1030 p1033
      have hn83 := ref45 p1032 p1027 p1028 p1029 p1030 p1033
      have hn84 := ref46 p1032 p1027 p1028 p1029 p1030 p1033
      rw [op_free hn81 hn82 hn83 hn84]
      have hn85 := ref47 p1032 p1027 p1028 p1029 p1030 p1033
      have hn86 := ref48 p1032 p1027 p1028 p1029 p1030 p1033
      rw [op_c3 p1032 (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029))) p1028 p1033 hn85 hn86]
    have hn87 := ref49 v1 p1027 p1028 p1029 p1030
    have hn88 := ref50 v1 p1027 p1028 p1029 p1030
    have hn89 := ref51 v1 p1027 p1028 p1029 p1030
    rw [op_free hm76 hn87 hn88 hn89]
    have hn90 := ref52 v1 p1027 p1028 p1029 p1030
    have hn91 := ref53 v1 p1027 p1028 p1029 p1030
    have hn92 := ref54 v1 p1027 p1028 p1029 p1030
    have hn93 := ref55 v1 p1027 p1028 p1029 p1030
    rw [op_free hn90 hn91 hn92 hn93]
    rw [op_c1 v1 (node p1027 (node (node (node (node p1028 p1028) p1029) (node (node p1027 p1027) p1030)) (node (node p1028 p1028) p1029))) p1028]
  by_cases hm94 : c4 v0 v2
  · obtain ⟨p1034, p1035, ea95, eb96⟩ := c4_elim hm94
    have e97 := (ea95).symm
    subst e97
    have e98 := (eb96).symm
    subst e98
    rw [op_c4 p1034 p1035 hm13 hm40 hm67]
    have hn99 := ref56 p1034 p1035
    have hn100 := ref57 p1034 p1035
    have hn101 := ref58 p1034 p1035
    have hn102 := ref59 p1034 p1035
    rw [op_free hn99 hn100 hn101 hn102]
    by_cases hm103 : c1 v1 (node (node (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035)))) (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035))))) (node (node p1034 p1034) p1035))
    · obtain ⟨p1036, p1037, p1038, ea104, eb105⟩ := c1_elim hm103
      have e106 := (ea104).symm
      subst e106
      have e107 := eb105
      subst e107
      rw [op_c1 (node (node (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035)))) (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035))))) (node (node p1034 p1034) p1035)) p1037 p1038]
      have hn108 := ref60 p1037 p1034 p1035 p1038
      have hn109 := ref61 p1037 p1034 p1035 p1038
      have hn110 := ref62 p1037 p1034 p1035 p1038
      have hn111 := ref63 p1037 p1034 p1035 p1038
      rw [op_free hn108 hn109 hn110 hn111]
      have hn112 := ref64 p1037 p1034 p1035 p1038
      have hn113 := ref65 p1037 p1034 p1035 p1038
      rw [op_c3 p1037 (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035)))) (node (node p1034 p1034) p1035) p1038 hn112 hn113]
    have hn114 := ref66 v1 p1034 p1035
    have hn115 := ref67 v1 p1034 p1035
    have hn116 := ref68 v1 p1034 p1035
    rw [op_free hm103 hn114 hn115 hn116]
    have hn117 := ref69 v1 p1034 p1035
    have hn118 := ref70 v1 p1034 p1035
    have hn119 := ref71 v1 p1034 p1035
    have hn120 := ref72 v1 p1034 p1035
    rw [op_free hn117 hn118 hn119 hn120]
    rw [op_c1 v1 (node p1034 (node p1034 (node (node (node (node p1034 p1034) p1035) (node (node p1034 p1034) p1035)) (node (node p1034 p1034) p1035)))) (node (node p1034 p1034) p1035)]
  rw [op_free hm13 hm40 hm67 hm94]
  have hn121 := ref73 v0 v2
  have hn122 := ref74 v0 v2
  have hn123 := ref75 v0 v2
  have hn124 := ref76 v0 v2
  rw [op_free hn121 hn122 hn123 hn124]
  by_cases hm125 : c1 v1 (node (node v0 v0) (node v0 v2))
  · obtain ⟨p1039, p1040, p1041, ea126, eb127⟩ := c1_elim hm125
    have e128 := (ea126).symm
    subst e128
    have e129 := eb127
    subst e129
    rw [op_c1 (node (node v0 v0) (node v0 v2)) p1040 p1041]
    have hn130 := ref77 p1040 v0 v2 p1041
    have hn131 := ref78 p1040 v0 v2 p1041
    have hn132 := ref79 p1040 v0 v2 p1041
    have hn133 := ref80 p1040 v0 v2 p1041
    rw [op_free hn130 hn131 hn132 hn133]
    have hn134 := ref81 p1040 v0 v2 p1041
    have hn135 := ref82 p1040 v0 v2 p1041
    rw [op_c3 p1040 v0 (node v0 v2) p1041 hn134 hn135]
  by_cases hm136 : c2 v1 (node (node v0 v0) (node v0 v2))
  · obtain ⟨p1042, p1043, p1044, p1045, ea137, eb138⟩ := c2_elim hm136
    have e139 := (ea137).symm
    subst e139
    have e140 := Tr.node.inj eb138
    have e141 := e140.1
    subst e141
    have e142 := Tr.node.inj e140.2
    have e143 := (e142.1).symm
    subst e143
    have e144 := (e142.2).symm
    subst e144
    rw [op_c2 p1042 (node (node p1044 p1044) (node p1044 p1044)) p1044 p1045 hm125]
    have hn145 := ref83 p1044 p1042 p1045
    have hn146 := ref84 p1044 p1042 p1045
    have hn147 := ref85 p1044 p1042 p1045
    have hn148 := ref86 p1044 p1042 p1045
    rw [op_free hn145 hn146 hn147 hn148]
    have hn149 := ref87 p1044 p1042 p1045
    rw [op_c2 p1044 p1042 (node p1044 p1044) (node (node (node (node p1044 p1044) (node p1044 p1044)) (node (node p1044 p1044) (node p1044 p1044))) p1045) hn149]
  have hn150 := ref88 v1 v0 v2
  have hn151 := ref89 v1 v0 v2
  rw [op_free hm125 hm136 hn150 hn151]
  have hn152 := ref90 v1 v0 v2
  have hn153 := ref91 v1 v0 v2
  have hn154 := ref92 v1 v0 v2
  have hn155 := ref93 v1 v0 v2
  rw [op_free hn152 hn153 hn154 hn155]
  rw [op_c1 v1 v0 (node v0 v2)]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v0 v2))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*(((z*x)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f v1 (f (f (f v2 v0) (f v0 v0)) v1))) :=
  ⟨M, (fun a b => mop b a), fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Afc54f63c18

#print axioms MDLab.TM10.Afc54f63c18.model
