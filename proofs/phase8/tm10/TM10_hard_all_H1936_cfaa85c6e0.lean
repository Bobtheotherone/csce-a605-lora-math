/-!
# A term model for  x = ((y*((x*x)*((z*(w*z))*z)))*y)*y  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Acfaa85c6e0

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

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) v3)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) v3)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) v3)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 (node (node v1 v1) v3)) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref13 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref14 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref15 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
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

theorem ref16 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref17 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref19 (v0 v1 : Tr) : ¬ c1 v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref20 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref21 (v0 v1 : Tr) : ¬ c3 v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref22 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref23 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))))) (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref24 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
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

theorem ref27 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref30 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))))) (node v0 (node (node (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1))) (node (node v0 v0) (node (node v1 (node (node (node v0 v0) (node v0 v0)) v2)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref31 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3))) := by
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

theorem ref32 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) v0 := by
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

theorem ref33 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) v0 := by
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
  have e10 := e8.2
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  have e15 := e11.2
  subst e15
  have e16 := Tr.node.inj eb
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) v0 := by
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

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node v2 v2) v4)) v3)))) v0 := by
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

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) := by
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

theorem ref40 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref41 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref42 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref45 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref46 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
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

theorem ref47 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref48 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))))) (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref49 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))))) (node (node (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref51 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3)))))))) := by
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
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3)))))))) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3)))))))) := by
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
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3))))))))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) (node (node (node v0 v0) (node v0 v0)) (node (node (node v1 v1) (node v1 v1)) (node (node (node (node v2 v2) (node v2 v2)) (node (node v2 v2) (node v2 v2))) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref56 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref57 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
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

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))))) (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))))) (node v0 (node (node (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3))))))) (node (node v0 v0) (node v1 (node v2 (node (node (node v0 v0) (node v0 v0)) (node (node v1 v1) (node (node v2 v2) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))))) := by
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

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) v0 := by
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

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) v0 := by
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
  have e10 := (e9.1).symm
  subst e10
  have e11 := e9.2
  subst e11
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) v0 := by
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

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5)))))))) v0 := by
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref66 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref67 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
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

theorem ref68 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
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

theorem ref69 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) := by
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

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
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

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref78 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))))) (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref79 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))))) (node (node (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref80 (v0 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref81 (v0 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref82 (v0 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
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

theorem ref83 (v0 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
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

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))))) (node v0 (node (node (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2))))) (node (node v0 v0) (node v1 (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node v1 v1) v3)) (node (node (node v0 v0) (node v0 v0)) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))))) := by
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
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) v0 := by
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

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) v0 := by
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
  have e13 := (e11.2).symm
  subst e13
  have e14 := Tr.node.inj e10.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := (e14.2).symm
  subst e18
  have e19 := e9.2
  subst e19
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) v0 := by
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

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4)))))) v0 := by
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref96 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref97 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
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

theorem ref98 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref99 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v1) (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref100 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref102 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref103 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 v1) v2) (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref105 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref106 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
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

theorem ref107 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref108 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref110 (v0 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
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

theorem ref111 (v0 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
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

theorem ref112 (v0 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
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

theorem ref113 (v0 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref114 (v0 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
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
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref115 (v0 : Tr) : ¬ c1 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 : Tr) : ¬ c2 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref117 (v0 : Tr) : ¬ c3 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref118 (v0 : Tr) : ¬ c4 (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 : Tr) : ¬ c1 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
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

theorem ref120 (v0 : Tr) : ¬ c2 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref121 (v0 : Tr) : ¬ c3 (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))))) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))))) (node (node (node v0 v0) (node v0 v0)) (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))))))) := by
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

theorem ref122 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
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
  have e11 := Tr.node.inj e10.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref123 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) v0 := by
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

theorem ref124 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := e11.2
  subst e14
  have e15 := Tr.node.inj eb
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref125 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) v0 := by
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

theorem ref126 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) v0 := by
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
  have e12 := Tr.node.inj e11.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref127 (v0 v1 : Tr) : ¬ c1 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 : Tr) : ¬ c2 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref129 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref130 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref131 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref132 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref133 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref134 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref137 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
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

theorem ref138 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref139 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2)))) (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref140 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2)))) (node (node (node (node v1 v1) (node (node v2 v3) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref141 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) := by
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
  have e7 := e6.1
  subst e7
  have e8 := e5.2
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref142 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref143 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) := by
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
  have e12 := (e3.2).symm
  subst e12
  have e13 := Tr.node.inj eb
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref144 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e3.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref145 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)))))) (node v0 (node (node v1 v1) (node (node (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2)) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))) (node (node v0 v0) (node (node (node v1 v1) (node v1 v1)) v2))))) := by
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
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref146 (v0 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref147 (v0 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref148 (v0 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref149 (v0 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref151 (v0 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref152 (v0 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref153 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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
  have e7 := (e1.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e6.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref155 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref156 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref157 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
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

theorem ref158 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v3) v2))) v0 := by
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

theorem ref159 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v3) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  have e9 := (e5.2).symm
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref160 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v3) v2))) v0 := by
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

theorem ref161 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v3) v2))) v0 := by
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
  have e9 := Tr.node.inj eb
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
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

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1 := by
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

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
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
  have e8 := (e1.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref167 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref168 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref169 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) v1) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) v2) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) v2) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref172 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) v2) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref173 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) v2) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref175 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref176 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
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

theorem ref177 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref178 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref179 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref180 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref181 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) := by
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
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref182 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))))) := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref183 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) v0 := by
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

theorem ref184 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref185 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) v0 := by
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
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref186 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5)))) v3) (node v2 (node (node v3 v3) (node (node v4 v4) (node (node v2 v2) v5))))))) v0 := by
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
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref187 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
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

theorem ref188 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref189 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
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

theorem ref190 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref191 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref192 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref193 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref194 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) v0) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref195 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) v1) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref196 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) v1) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref197 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) v1) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref198 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) v1) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref199 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref200 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref201 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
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

theorem ref202 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref203 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref204 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))))) (node (node (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) (node (node v0 v0) v6)) (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref205 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) := by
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
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref207 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)))) := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref208 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) v0 := by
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

theorem ref209 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref210 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) v0 := by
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
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref211 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3)) v2) (node (node (node (node v2 v2) v3) (node (node v4 v4) v5)) (node (node v2 v2) v3))))) v0 := by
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
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref212 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref213 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref214 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref215 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref216 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref217 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref218 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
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

theorem ref219 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1)) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref220 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref221 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref222 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref223 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref224 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref225 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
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

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref228 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref229 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))))) (node (node (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref230 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref231 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref232 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref233 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) v0 := by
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

theorem ref234 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref235 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) v0 := by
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref236 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3))) (node (node v2 v2) v3)) (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))))) v0 := by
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
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref237 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref238 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v0) := by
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
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref239 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v0) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref240 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref241 (v0 v1 : Tr) : ¬ c1 (node v0 (node v1 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref242 (v0 v1 : Tr) : ¬ c2 (node v0 (node v1 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref243 (v0 v1 : Tr) : ¬ c3 (node v0 (node v1 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref244 (v0 v1 : Tr) : ¬ c4 (node v0 (node v1 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref245 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref246 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref247 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref248 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref249 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref250 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref251 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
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

theorem ref252 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref253 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref254 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref255 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) := by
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
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref256 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref257 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2)) := by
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
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref258 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) v0 := by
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

theorem ref259 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref260 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) v0 := by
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
  exact absurd (congrArg sz e11.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref261 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 (node v3 v2)) v2))) v0 := by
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
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 (op v3 v2)) v2))) v1) v1) := by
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
    by_cases hm18 : c1 v2 p1015
    · obtain ⟨p1017, p1018, p1019, ea19, eb20⟩ := c1_elim hm18
      have e21 := (ea19).symm
      subst e21
      have e22 := eb20
      subst e22
      rw [op_c1 p1015 p1018 p1019]
      have hn23 := ref5 p1018 p1015 p1019
      have hn24 := ref6 p1018 p1015 p1019
      have hn25 := ref7 p1018 p1015 p1019
      have hn26 := ref8 p1018 p1015 p1019
      rw [op_free hn23 hn24 hn25 hn26]
      have hn27 := ref9 v0 p1018 p1015 p1019
      have hn28 := ref10 v0 p1018 p1015 p1019
      have hn29 := ref11 v0 p1018 p1015 p1019
      have hn30 := ref12 v0 p1018 p1015 p1019
      rw [op_free hn27 hn28 hn29 hn30]
      by_cases hm31 : c1 v1 (node (node v0 v0) (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015)))
      · obtain ⟨p1020, p1021, p1022, ea32, eb33⟩ := c1_elim hm31
        have e34 := (ea32).symm
        subst e34
        have e35 := eb33
        subst e35
        rw [op_c1 (node (node v0 v0) (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015))) p1021 p1022]
        have hn36 := ref13 p1021 v0 p1018 p1015 p1019 p1022
        have hn37 := ref14 p1021 v0 p1018 p1015 p1019 p1022
        have hn38 := ref15 p1021 v0 p1018 p1015 p1019 p1022
        have hn39 := ref16 p1021 v0 p1018 p1015 p1019 p1022
        rw [op_free hn36 hn37 hn38 hn39]
        have hn40 := ref17 p1021 v0 p1018 p1015 p1019 p1022
        have hn41 := ref18 p1021 v0 p1018 p1015 p1019 p1022
        rw [op_c3 p1021 v0 (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015)) p1022 hn40 hn41]
      by_cases hm42 : c2 v1 (node (node v0 v0) (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015)))
      · obtain ⟨p1023, p1024, p1025, p1026, ea43, eb44⟩ := c2_elim hm42
        have e45 := (ea43).symm
        subst e45
        have e46 := Tr.node.inj eb44
        have e47 := e46.1
        subst e47
        have e48 := Tr.node.inj e46.2
        have e49 := (e48.1).symm
        subst e49
        have e50 := Tr.node.inj e48.2
        have e51 := Tr.node.inj e50.1
        have e52 := e51.1
        subst e52
        have e53 := e51.2
        subst e53
        have e54 := Tr.node.inj e50.2
        have e55 := Tr.node.inj e54.1
        have e56 := Tr.node.inj e55.1
        have e57 := (e56.1).symm
        subst e57
        have e58 := e54.2
        subst e58
        rw [op_c2 (node (node (node v0 v0) (node v0 v0)) p1019) (node v0 v0) v0 p1019 hm31]
        have hn59 := ref19 v0 p1019
        have hn60 := ref20 v0 p1019
        have hn61 := ref21 v0 p1019
        have hn62 := ref22 v0 p1019
        rw [op_free hn59 hn60 hn61 hn62]
        have hn63 := ref23 v0 p1019
        rw [op_c2 v0 (node (node (node v0 v0) (node v0 v0)) p1019) v0 (node (node (node v0 v0) (node v0 v0)) p1019) hn63]
      by_cases hm64 : c3 v1 (node (node v0 v0) (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015)))
      · obtain ⟨p1027, p1028, p1029, p1030, ea65, eb66⟩ := c3_elim hm64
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
        rw [op_c3 p1027 p1027 (node (node p1015 (node (node (node p1027 p1027) (node p1027 p1027)) p1019)) p1015) (node (node p1015 (node (node (node p1027 p1027) (node p1027 p1027)) p1019)) p1015) hm31 hm42]
        have hn78 := ref24 p1027 p1015 p1019
        have hn79 := ref25 p1027 p1015 p1019
        have hn80 := ref26 p1027 p1015 p1019
        have hn81 := ref27 p1027 p1015 p1019
        rw [op_free hn78 hn79 hn80 hn81]
        have hn82 := ref28 p1027 p1015 p1019
        have hn83 := ref29 p1027 p1015 p1019
        have hn84 := ref30 p1027 p1015 p1019
        rw [op_c4 p1027 (node (node p1015 (node (node (node p1027 p1027) (node p1027 p1027)) p1019)) p1015) hn82 hn83 hn84]
      have hn85 := ref31 v1 v0 p1018 p1015 p1019
      rw [op_free hm31 hm42 hm64 hn85]
      have hn86 := ref32 v1 v0 p1018 p1015 p1019
      have hn87 := ref33 v1 v0 p1018 p1015 p1019
      have hn88 := ref34 v1 v0 p1018 p1015 p1019
      have hn89 := ref35 v1 v0 p1018 p1015 p1019
      rw [op_free hn86 hn87 hn88 hn89]
      rw [op_c1 v1 v0 (node p1018 (node (node p1015 (node (node p1018 p1018) p1019)) p1015))]
    by_cases hm90 : c2 v2 p1015
    · obtain ⟨p1031, p1032, p1033, p1034, ea91, eb92⟩ := c2_elim hm90
      have e93 := (ea91).symm
      subst e93
      have e94 := (eb92).symm
      subst e94
      rw [op_c2 p1031 p1032 p1033 p1034 hm18]
      have hn95 := ref36 p1033 p1031 p1032 p1034
      have hn96 := ref37 p1033 p1031 p1032 p1034
      have hn97 := ref38 p1033 p1031 p1032 p1034
      have hn98 := ref39 p1033 p1031 p1032 p1034
      rw [op_free hn95 hn96 hn97 hn98]
      have hn99 := ref40 v0 p1033 p1031 p1032 p1034
      have hn100 := ref41 v0 p1033 p1031 p1032 p1034
      have hn101 := ref42 v0 p1033 p1031 p1032 p1034
      have hn102 := ref43 v0 p1033 p1031 p1032 p1034
      rw [op_free hn99 hn100 hn101 hn102]
      by_cases hm103 : c1 v1 (node (node v0 v0) (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))))
      · obtain ⟨p1035, p1036, p1037, ea104, eb105⟩ := c1_elim hm103
        have e106 := (ea104).symm
        subst e106
        have e107 := eb105
        subst e107
        rw [op_c1 (node (node v0 v0) (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))) p1036 p1037]
        have hn108 := ref44 p1036 v0 p1033 p1031 p1032 p1034 p1037
        have hn109 := ref45 p1036 v0 p1033 p1031 p1032 p1034 p1037
        have hn110 := ref46 p1036 v0 p1033 p1031 p1032 p1034 p1037
        have hn111 := ref47 p1036 v0 p1033 p1031 p1032 p1034 p1037
        rw [op_free hn108 hn109 hn110 hn111]
        have hn112 := ref48 p1036 v0 p1033 p1031 p1032 p1034 p1037
        have hn113 := ref49 p1036 v0 p1033 p1031 p1032 p1034 p1037
        rw [op_c3 p1036 v0 (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))) p1037 hn112 hn113]
      by_cases hm114 : c2 v1 (node (node v0 v0) (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))))
      · obtain ⟨p1038, p1039, p1040, p1041, ea115, eb116⟩ := c2_elim hm114
        have e117 := (ea115).symm
        subst e117
        have e118 := Tr.node.inj eb116
        have e119 := e118.1
        subst e119
        have e120 := Tr.node.inj e118.2
        have e121 := (e120.1).symm
        subst e121
        have e122 := Tr.node.inj e120.2
        have e123 := (e122.1).symm
        subst e123
        have e124 := Tr.node.inj e122.2
        have e125 := (e124.1).symm
        subst e125
        have e126 := e124.2
        subst e126
        rw [op_c2 p1038 (node v0 v0) p1040 (node (node (node p1040 p1040) (node p1040 p1040)) (node (node (node p1038 p1038) (node p1038 p1038)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1034))) hm103]
        have hn127 := ref50 p1040 p1038 v0 p1034
        have hn128 := ref51 p1040 p1038 v0 p1034
        have hn129 := ref52 p1040 p1038 v0 p1034
        have hn130 := ref53 p1040 p1038 v0 p1034
        rw [op_free hn127 hn128 hn129 hn130]
        have hn131 := ref54 p1040 p1038 v0 p1034
        rw [op_c2 p1040 p1038 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node p1040 p1040) (node p1040 p1040)) (node (node (node p1038 p1038) (node p1038 p1038)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1034)))) hn131]
      by_cases hm132 : c3 v1 (node (node v0 v0) (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))))
      · obtain ⟨p1042, p1043, p1044, p1045, ea133, eb134⟩ := c3_elim hm132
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
        rw [op_c3 p1042 p1042 (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))) hm103 hm114]
        have hn146 := ref55 p1042 p1031 p1032 p1034
        have hn147 := ref56 p1042 p1031 p1032 p1034
        have hn148 := ref57 p1042 p1031 p1032 p1034
        have hn149 := ref58 p1042 p1031 p1032 p1034
        rw [op_free hn146 hn147 hn148 hn149]
        have hn150 := ref59 p1042 p1031 p1032 p1034
        by_cases hm151 : c2 (node p1042 (node p1042 (node (node (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))) (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))) (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))))) (node p1042 (node (node (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034)))))) (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))) (node (node p1042 p1042) (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))))
        · obtain ⟨p1046, p1047, p1048, p1049, ea152, eb153⟩ := c2_elim hm151
          have e154 := Tr.node.inj ea152
          have e155 := e154.1
          subst e155
          have e156 := Tr.node.inj e154.2
          have e157 := e156.1
          subst e157
          have e158 := Tr.node.inj e156.2
          have e159 := Tr.node.inj e158.1
          have e160 := e159.1
          subst e160
          have e161 := Tr.node.inj e158.2
          have e162 := Tr.node.inj e161.2
          have e163 := (e162.1).symm
          subst e163
          have e164 := e162.2
          subst e164
          rw [op_c2 p1042 p1042 (node (node p1042 p1042) (node (node p1042 p1042) (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1032 p1032) p1034)))))) (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1032 p1032) p1034)))) hn150]
        have hn165 := ref60 p1042 p1031 p1032 p1034
        rw [op_c4 p1042 (node p1031 (node p1032 (node (node (node p1042 p1042) (node p1042 p1042)) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))) hn150 hm151 hn165]
      have hn166 := ref61 v1 v0 p1033 p1031 p1032 p1034
      rw [op_free hm103 hm114 hm132 hn166]
      have hn167 := ref62 v1 v0 p1033 p1031 p1032 p1034
      have hn168 := ref63 v1 v0 p1033 p1031 p1032 p1034
      have hn169 := ref64 v1 v0 p1033 p1031 p1032 p1034
      have hn170 := ref65 v1 v0 p1033 p1031 p1032 p1034
      rw [op_free hn167 hn168 hn169 hn170]
      rw [op_c1 v1 v0 (node p1033 (node p1031 (node p1032 (node (node p1033 p1033) (node (node p1031 p1031) (node (node p1032 p1032) p1034))))))]
    by_cases hm171 : c3 v2 p1015
    · obtain ⟨p1050, p1051, p1052, p1053, ea172, eb173⟩ := c3_elim hm171
      have e174 := (ea172).symm
      subst e174
      have e175 := (eb173).symm
      subst e175
      rw [op_c3 p1050 p1051 p1052 p1053 hm18 hm90]
      have hn176 := ref66 p1051 p1050 p1052 p1053
      have hn177 := ref67 p1051 p1050 p1052 p1053
      have hn178 := ref68 p1051 p1050 p1052 p1053
      have hn179 := ref69 p1051 p1050 p1052 p1053
      rw [op_free hn176 hn177 hn178 hn179]
      have hn180 := ref70 v0 p1051 p1050 p1052 p1053
      have hn181 := ref71 v0 p1051 p1050 p1052 p1053
      have hn182 := ref72 v0 p1051 p1050 p1052 p1053
      have hn183 := ref73 v0 p1051 p1050 p1052 p1053
      rw [op_free hn180 hn181 hn182 hn183]
      by_cases hm184 : c1 v1 (node (node v0 v0) (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052)))))
      · obtain ⟨p1054, p1055, p1056, ea185, eb186⟩ := c1_elim hm184
        have e187 := (ea185).symm
        subst e187
        have e188 := eb186
        subst e188
        rw [op_c1 (node (node v0 v0) (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052))))) p1055 p1056]
        have hn189 := ref74 p1055 v0 p1051 p1050 p1052 p1053 p1056
        have hn190 := ref75 p1055 v0 p1051 p1050 p1052 p1053 p1056
        have hn191 := ref76 p1055 v0 p1051 p1050 p1052 p1053 p1056
        have hn192 := ref77 p1055 v0 p1051 p1050 p1052 p1053 p1056
        rw [op_free hn189 hn190 hn191 hn192]
        have hn193 := ref78 p1055 v0 p1051 p1050 p1052 p1053 p1056
        have hn194 := ref79 p1055 v0 p1051 p1050 p1052 p1053 p1056
        rw [op_c3 p1055 v0 (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052)))) p1056 hn193 hn194]
      by_cases hm195 : c2 v1 (node (node v0 v0) (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052)))))
      · obtain ⟨p1057, p1058, p1059, p1060, ea196, eb197⟩ := c2_elim hm195
        have e198 := (ea196).symm
        subst e198
        have e199 := Tr.node.inj eb197
        have e200 := e199.1
        subst e200
        have e201 := Tr.node.inj e199.2
        have e202 := (e201.1).symm
        subst e202
        have e203 := Tr.node.inj e201.2
        have e204 := (e203.1).symm
        subst e204
        have e205 := Tr.node.inj e203.2
        have e206 := Tr.node.inj e205.1
        have e207 := Tr.node.inj e206.1
        have e208 := e207.1
        subst e208
        have e209 := (e207.2).symm
        subst e209
        have e210 := Tr.node.inj e206.2
        have e211 := Tr.node.inj e210.1
        have e212 := Tr.node.inj e211.1
        have e213 := e212.1
        subst e213
        have e214 := (e210.2).symm
        subst e214
        have e215 := e205.2
        subst e215
        rw [op_c2 p1057 (node (node (node p1057 p1057) (node p1057 p1057)) (node (node p1057 p1057) (node p1057 p1057))) p1057 (node (node (node p1057 p1057) (node p1057 p1057)) (node (node p1057 p1057) (node p1057 p1057))) hm184]
        have hn216 := ref80 p1057
        have hn217 := ref81 p1057
        have hn218 := ref82 p1057
        have hn219 := ref83 p1057
        rw [op_free hn216 hn217 hn218 hn219]
        have hn220 := ref84 p1057
        rw [op_c2 p1057 p1057 (node (node p1057 p1057) (node p1057 p1057)) (node (node (node (node (node p1057 p1057) (node p1057 p1057)) (node (node p1057 p1057) (node p1057 p1057))) (node (node (node p1057 p1057) (node p1057 p1057)) (node (node p1057 p1057) (node p1057 p1057)))) (node (node (node p1057 p1057) (node p1057 p1057)) (node (node p1057 p1057) (node p1057 p1057)))) hn220]
      by_cases hm221 : c3 v1 (node (node v0 v0) (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052)))))
      · obtain ⟨p1061, p1062, p1063, p1064, ea222, eb223⟩ := c3_elim hm221
        have e224 := (ea222).symm
        subst e224
        have e225 := Tr.node.inj eb223
        have e226 := Tr.node.inj e225.1
        have e227 := (e226.1).symm
        subst e227
        have e228 := Tr.node.inj e226.2
        have e229 := Tr.node.inj e228.1
        have e230 := (e229.1).symm
        subst e230
        have e231 := e228.2
        subst e231
        have e232 := Tr.node.inj e225.2
        have e233 := (e232.1).symm
        subst e233
        have e234 := e232.2
        subst e234
        rw [op_c3 p1061 p1061 (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))) hm184 hm195]
        have hn235 := ref85 p1061 p1050 p1052 p1053
        have hn236 := ref86 p1061 p1050 p1052 p1053
        have hn237 := ref87 p1061 p1050 p1052 p1053
        have hn238 := ref88 p1061 p1050 p1052 p1053
        rw [op_free hn235 hn236 hn237 hn238]
        have hn239 := ref89 p1061 p1050 p1052 p1053
        by_cases hm240 : c2 (node p1061 (node p1061 (node (node (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052)))) (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))))) (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))))))) (node p1061 (node (node (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052)))) (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))))) (node (node p1061 p1061) (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))))))
        · obtain ⟨p1065, p1066, p1067, p1068, ea241, eb242⟩ := c2_elim hm240
          have e243 := Tr.node.inj ea241
          have e244 := e243.1
          subst e244
          have e245 := Tr.node.inj e243.2
          have e246 := e245.1
          subst e246
          have e247 := Tr.node.inj e245.2
          have e248 := Tr.node.inj e247.1
          have e249 := e248.1
          subst e249
          have e250 := Tr.node.inj e247.2
          have e251 := Tr.node.inj e250.2
          have e252 := (e251.1).symm
          subst e252
          have e253 := e251.2
          subst e253
          rw [op_c2 p1061 p1061 (node (node p1061 p1061) (node (node p1061 p1061) (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node (node p1061 p1061) (node p1061 p1061)) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052)))) (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node (node p1061 p1061) (node p1061 p1061)) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052)) hn239]
        have hn254 := ref90 p1061 p1050 p1052 p1053
        rw [op_c4 p1061 (node p1050 (node (node (node (node (node p1061 p1061) (node p1061 p1061)) p1052) (node (node p1050 p1050) p1053)) (node (node (node p1061 p1061) (node p1061 p1061)) p1052))) hn239 hm240 hn254]
      have hn255 := ref91 v1 v0 p1051 p1050 p1052 p1053
      rw [op_free hm184 hm195 hm221 hn255]
      have hn256 := ref92 v1 v0 p1051 p1050 p1052 p1053
      have hn257 := ref93 v1 v0 p1051 p1050 p1052 p1053
      have hn258 := ref94 v1 v0 p1051 p1050 p1052 p1053
      have hn259 := ref95 v1 v0 p1051 p1050 p1052 p1053
      rw [op_free hn256 hn257 hn258 hn259]
      rw [op_c1 v1 v0 (node p1051 (node p1050 (node (node (node (node p1051 p1051) p1052) (node (node p1050 p1050) p1053)) (node (node p1051 p1051) p1052))))]
    by_cases hm260 : c4 v2 p1015
    · obtain ⟨p1069, p1070, ea261, eb262⟩ := c4_elim hm260
      have e263 := (ea261).symm
      subst e263
      have e264 := (eb262).symm
      subst e264
      rw [op_c4 p1069 p1070 hm18 hm90 hm171]
      have hn265 := ref96 p1069 p1070
      have hn266 := ref97 p1069 p1070
      have hn267 := ref98 p1069 p1070
      have hn268 := ref99 p1069 p1070
      rw [op_free hn265 hn266 hn267 hn268]
      have hn269 := ref100 v0 p1069 p1070
      have hn270 := ref101 v0 p1069 p1070
      have hn271 := ref102 v0 p1069 p1070
      have hn272 := ref103 v0 p1069 p1070
      rw [op_free hn269 hn270 hn271 hn272]
      by_cases hm273 : c1 v1 (node (node v0 v0) (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070))))))
      · obtain ⟨p1071, p1072, p1073, ea274, eb275⟩ := c1_elim hm273
        have e276 := (ea274).symm
        subst e276
        have e277 := eb275
        subst e277
        rw [op_c1 (node (node v0 v0) (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070)))))) p1072 p1073]
        have hn278 := ref104 p1072 v0 p1069 p1070 p1073
        have hn279 := ref105 p1072 v0 p1069 p1070 p1073
        have hn280 := ref106 p1072 v0 p1069 p1070 p1073
        have hn281 := ref107 p1072 v0 p1069 p1070 p1073
        rw [op_free hn278 hn279 hn280 hn281]
        have hn282 := ref108 p1072 v0 p1069 p1070 p1073
        have hn283 := ref109 p1072 v0 p1069 p1070 p1073
        rw [op_c3 p1072 v0 (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070))))) p1073 hn282 hn283]
      by_cases hm284 : c2 v1 (node (node v0 v0) (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070))))))
      · obtain ⟨p1074, p1075, p1076, p1077, ea285, eb286⟩ := c2_elim hm284
        have e287 := (ea285).symm
        subst e287
        have e288 := Tr.node.inj eb286
        have e289 := e288.1
        subst e289
        have e290 := Tr.node.inj e288.2
        have e291 := Tr.node.inj e290.1
        have e292 := e291.1
        subst e292
        have e293 := (e291.2).symm
        subst e293
        have e294 := Tr.node.inj e290.2
        have e295 := (e294.1).symm
        subst e295
        have e296 := Tr.node.inj e294.2
        have e297 := Tr.node.inj e296.1
        have e298 := (e297.1).symm
        subst e298
        have e299 := e296.2
        subst e299
        rw [op_c2 (node v0 v0) (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) hm273]
        have hn300 := ref110 v0
        have hn301 := ref111 v0
        have hn302 := ref112 v0
        have hn303 := ref113 v0
        rw [op_free hn300 hn301 hn302 hn303]
        have hn304 := ref114 v0
        rw [op_c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node v0 v0) v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))) hn304]
      by_cases hm305 : c3 v1 (node (node v0 v0) (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070))))))
      · obtain ⟨p1078, p1079, p1080, p1081, ea306, eb307⟩ := c3_elim hm305
        have e308 := (ea306).symm
        subst e308
        have e309 := Tr.node.inj eb307
        have e310 := Tr.node.inj e309.1
        have e311 := (e310.1).symm
        subst e311
        have e312 := Tr.node.inj e310.2
        have e313 := Tr.node.inj e312.1
        have e314 := (e313.1).symm
        subst e314
        have e315 := e312.2
        subst e315
        have e316 := Tr.node.inj e309.2
        have e317 := Tr.node.inj e316.1
        have e318 := e317.1
        subst e318
        have e319 := (e317.2).symm
        subst e319
        have e320 := e316.2
        subst e320
        rw [op_c3 (node p1069 p1069) (node p1069 p1069) (node p1069 (node p1069 (node (node (node (node p1069 p1069) (node p1069 p1069)) (node (node p1069 p1069) (node p1069 p1069))) (node (node p1069 p1069) (node p1069 p1069))))) (node p1069 (node p1069 (node (node (node (node p1069 p1069) (node p1069 p1069)) (node (node p1069 p1069) (node p1069 p1069))) (node (node p1069 p1069) (node p1069 p1069))))) hm273 hm284]
        have hn321 := ref115 p1069
        have hn322 := ref116 p1069
        have hn323 := ref117 p1069
        have hn324 := ref118 p1069
        rw [op_free hn321 hn322 hn323 hn324]
        have hn325 := ref119 p1069
        have hn326 := ref120 p1069
        have hn327 := ref121 p1069
        rw [op_c4 (node p1069 p1069) (node p1069 (node p1069 (node (node (node (node p1069 p1069) (node p1069 p1069)) (node (node p1069 p1069) (node p1069 p1069))) (node (node p1069 p1069) (node p1069 p1069))))) hn325 hn326 hn327]
      have hn328 := ref122 v1 v0 p1069 p1070
      rw [op_free hm273 hm284 hm305 hn328]
      have hn329 := ref123 v1 v0 p1069 p1070
      have hn330 := ref124 v1 v0 p1069 p1070
      have hn331 := ref125 v1 v0 p1069 p1070
      have hn332 := ref126 v1 v0 p1069 p1070
      rw [op_free hn329 hn330 hn331 hn332]
      rw [op_c1 v1 v0 (node (node (node p1069 p1069) p1070) (node p1069 (node p1069 (node (node (node (node p1069 p1069) p1070) (node (node p1069 p1069) p1070)) (node (node p1069 p1069) p1070)))))]
    rw [op_free hm18 hm90 hm171 hm260]
    have hn333 := ref127 v2 p1015
    have hn334 := ref128 v2 p1015
    have hn335 := ref129 v2 p1015
    have hn336 := ref130 v2 p1015
    rw [op_free hn333 hn334 hn335 hn336]
    have hn337 := ref131 v0 v2 p1015
    have hn338 := ref132 v0 v2 p1015
    have hn339 := ref133 v0 v2 p1015
    have hn340 := ref134 v0 v2 p1015
    rw [op_free hn337 hn338 hn339 hn340]
    by_cases hm341 : c1 v1 (node (node v0 v0) (node (node v2 p1015) v2))
    · obtain ⟨p1082, p1083, p1084, ea342, eb343⟩ := c1_elim hm341
      have e344 := (ea342).symm
      subst e344
      have e345 := eb343
      subst e345
      rw [op_c1 (node (node v0 v0) (node (node v2 p1015) v2)) p1083 p1084]
      have hn346 := ref135 p1083 v0 v2 p1015 p1084
      have hn347 := ref136 p1083 v0 v2 p1015 p1084
      have hn348 := ref137 p1083 v0 v2 p1015 p1084
      have hn349 := ref138 p1083 v0 v2 p1015 p1084
      rw [op_free hn346 hn347 hn348 hn349]
      have hn350 := ref139 p1083 v0 v2 p1015 p1084
      have hn351 := ref140 p1083 v0 v2 p1015 p1084
      rw [op_c3 p1083 v0 (node (node v2 p1015) v2) p1084 hn350 hn351]
    by_cases hm352 : c2 v1 (node (node v0 v0) (node (node v2 p1015) v2))
    · obtain ⟨p1085, p1086, p1087, p1088, ea353, eb354⟩ := c2_elim hm352
      have e355 := (ea353).symm
      subst e355
      have e356 := Tr.node.inj eb354
      have e357 := e356.1
      subst e357
      have e358 := Tr.node.inj e356.2
      have e359 := Tr.node.inj e358.1
      have e360 := e359.1
      subst e360
      have e361 := (e359.2).symm
      subst e361
      have e362 := (e358.2).symm
      subst e362
      rw [op_c2 p1085 (node v0 v0) (node (node p1085 p1085) (node (node (node v0 v0) (node v0 v0)) p1088)) p1088 hm341]
      have hn363 := ref141 p1085 v0 p1088
      have hn364 := ref142 p1085 v0 p1088
      have hn365 := ref143 p1085 v0 p1088
      have hn366 := ref144 p1085 v0 p1088
      rw [op_free hn363 hn364 hn365 hn366]
      have hn367 := ref145 p1085 v0 p1088
      rw [op_c2 (node (node p1085 p1085) (node (node (node v0 v0) (node v0 v0)) p1088)) p1085 v0 (node (node (node v0 v0) (node v0 v0)) p1088) hn367]
    by_cases hm368 : c3 v1 (node (node v0 v0) (node (node v2 p1015) v2))
    · obtain ⟨p1089, p1090, p1091, p1092, ea369, eb370⟩ := c3_elim hm368
      have e371 := (ea369).symm
      subst e371
      have e372 := Tr.node.inj eb370
      have e373 := Tr.node.inj e372.1
      have e374 := (e373.1).symm
      subst e374
      have e375 := Tr.node.inj e373.2
      have e376 := Tr.node.inj e375.1
      have e377 := (e376.1).symm
      subst e377
      have e378 := e375.2
      subst e378
      have e379 := Tr.node.inj e372.2
      have e380 := Tr.node.inj e379.1
      have e381 := e380.1
      subst e381
      have e382 := (e380.2).symm
      subst e382
      have e383 := e379.2
      subst e383
      rw [op_c3 v2 v2 v2 v2 hm341 hm352]
      have hn384 := ref146 v2
      have hn385 := ref147 v2
      have hn386 := ref148 v2
      have hn387 := ref149 v2
      rw [op_free hn384 hn385 hn386 hn387]
      have hn388 := ref150 v2
      have hn389 := ref151 v2
      have hn390 := ref152 v2
      rw [op_c4 v2 v2 hn388 hn389 hn390]
    by_cases hm391 : c4 v1 (node (node v0 v0) (node (node v2 p1015) v2))
    · obtain ⟨p1093, p1094, ea392, eb393⟩ := c4_elim hm391
      have e394 := (ea392).symm
      subst e394
      have e395 := Tr.node.inj eb393
      have e396 := e395.1
      subst e396
      have e397 := Tr.node.inj e395.2
      have e398 := Tr.node.inj e397.1
      have e399 := (e398.1).symm
      subst e399
      have e400 := (e398.2).symm
      subst e400
      rw [op_c4 (node v0 v0) p1094 hm341 hm352 hm368]
      have hn401 := ref153 v0 p1094
      have hn402 := ref154 v0 p1094
      have hn403 := ref155 v0 p1094
      have hn404 := ref156 v0 p1094
      rw [op_free hn401 hn402 hn403 hn404]
      have hn405 := ref157 v0 p1094
      rw [op_c2 (node (node (node v0 v0) (node v0 v0)) p1094) (node v0 v0) v0 p1094 hn405]
    rw [op_free hm341 hm352 hm368 hm391]
    have hn406 := ref158 v1 v0 v2 p1015
    have hn407 := ref159 v1 v0 v2 p1015
    have hn408 := ref160 v1 v0 v2 p1015
    have hn409 := ref161 v1 v0 v2 p1015
    rw [op_free hn406 hn407 hn408 hn409]
    rw [op_c1 v1 v0 (node (node v2 p1015) v2)]
  by_cases hm410 : c2 v3 v2
  · obtain ⟨p1095, p1096, p1097, p1098, ea411, eb412⟩ := c2_elim hm410
    have e413 := (ea411).symm
    subst e413
    have e414 := (eb412).symm
    subst e414
    rw [op_c2 p1095 p1096 p1097 p1098 hm13]
    have hn415 := ref162 p1096 p1097 p1095 p1098
    have hn416 := ref163 p1096 p1097 p1095 p1098
    have hn417 := ref164 p1096 p1097 p1095 p1098
    have hn418 := ref165 p1096 p1097 p1095 p1098
    rw [op_free hn415 hn416 hn417 hn418]
    have hn419 := ref166 p1096 p1097 p1095 p1098
    have hn420 := ref167 p1096 p1097 p1095 p1098
    have hn421 := ref168 p1096 p1097 p1095 p1098
    have hn422 := ref169 p1096 p1097 p1095 p1098
    rw [op_free hn419 hn420 hn421 hn422]
    have hn423 := ref170 v0 p1096 p1097 p1095 p1098
    have hn424 := ref171 v0 p1096 p1097 p1095 p1098
    have hn425 := ref172 v0 p1096 p1097 p1095 p1098
    have hn426 := ref173 v0 p1096 p1097 p1095 p1098
    rw [op_free hn423 hn424 hn425 hn426]
    by_cases hm427 : c1 v1 (node (node v0 v0) (node (node (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))) p1097) (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098))))))
    · obtain ⟨p1099, p1100, p1101, ea428, eb429⟩ := c1_elim hm427
      have e430 := (ea428).symm
      subst e430
      have e431 := eb429
      subst e431
      rw [op_c1 (node (node v0 v0) (node (node (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))) p1097) (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))))) p1100 p1101]
      have hn432 := ref174 p1100 v0 p1096 p1097 p1095 p1098 p1101
      have hn433 := ref175 p1100 v0 p1096 p1097 p1095 p1098 p1101
      have hn434 := ref176 p1100 v0 p1096 p1097 p1095 p1098 p1101
      have hn435 := ref177 p1100 v0 p1096 p1097 p1095 p1098 p1101
      rw [op_free hn432 hn433 hn434 hn435]
      have hn436 := ref178 p1100 v0 p1096 p1097 p1095 p1098 p1101
      have hn437 := ref179 p1100 v0 p1096 p1097 p1095 p1098 p1101
      rw [op_c3 p1100 v0 (node (node (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))) p1097) (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098))))) p1101 hn436 hn437]
    have hn438 := ref180 v1 v0 p1096 p1097 p1095 p1098
    have hn439 := ref181 v1 v0 p1096 p1097 p1095 p1098
    have hn440 := ref182 v1 v0 p1096 p1097 p1095 p1098
    rw [op_free hm427 hn438 hn439 hn440]
    have hn441 := ref183 v1 v0 p1096 p1097 p1095 p1098
    have hn442 := ref184 v1 v0 p1096 p1097 p1095 p1098
    have hn443 := ref185 v1 v0 p1096 p1097 p1095 p1098
    have hn444 := ref186 v1 v0 p1096 p1097 p1095 p1098
    rw [op_free hn441 hn442 hn443 hn444]
    rw [op_c1 v1 v0 (node (node (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))) p1097) (node p1096 (node (node p1097 p1097) (node (node p1095 p1095) (node (node p1096 p1096) p1098)))))]
  by_cases hm445 : c3 v3 v2
  · obtain ⟨p1102, p1103, p1104, p1105, ea446, eb447⟩ := c3_elim hm445
    have e448 := (ea446).symm
    subst e448
    have e449 := (eb447).symm
    subst e449
    rw [op_c3 p1102 p1103 p1104 p1105 hm13 hm410]
    have hn450 := ref187 p1103 p1104 p1102 p1105
    have hn451 := ref188 p1103 p1104 p1102 p1105
    have hn452 := ref189 p1103 p1104 p1102 p1105
    have hn453 := ref190 p1103 p1104 p1102 p1105
    rw [op_free hn450 hn451 hn452 hn453]
    have hn454 := ref191 p1103 p1104 p1102 p1105
    have hn455 := ref192 p1103 p1104 p1102 p1105
    have hn456 := ref193 p1103 p1104 p1102 p1105
    have hn457 := ref194 p1103 p1104 p1102 p1105
    rw [op_free hn454 hn455 hn456 hn457]
    have hn458 := ref195 v0 p1103 p1104 p1102 p1105
    have hn459 := ref196 v0 p1103 p1104 p1102 p1105
    have hn460 := ref197 v0 p1103 p1104 p1102 p1105
    have hn461 := ref198 v0 p1103 p1104 p1102 p1105
    rw [op_free hn458 hn459 hn460 hn461]
    by_cases hm462 : c1 v1 (node (node v0 v0) (node (node (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)) p1103) (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104))))
    · obtain ⟨p1106, p1107, p1108, ea463, eb464⟩ := c1_elim hm462
      have e465 := (ea463).symm
      subst e465
      have e466 := eb464
      subst e466
      rw [op_c1 (node (node v0 v0) (node (node (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)) p1103) (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)))) p1107 p1108]
      have hn467 := ref199 p1107 v0 p1103 p1104 p1102 p1105 p1108
      have hn468 := ref200 p1107 v0 p1103 p1104 p1102 p1105 p1108
      have hn469 := ref201 p1107 v0 p1103 p1104 p1102 p1105 p1108
      have hn470 := ref202 p1107 v0 p1103 p1104 p1102 p1105 p1108
      rw [op_free hn467 hn468 hn469 hn470]
      have hn471 := ref203 p1107 v0 p1103 p1104 p1102 p1105 p1108
      have hn472 := ref204 p1107 v0 p1103 p1104 p1102 p1105 p1108
      rw [op_c3 p1107 v0 (node (node (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)) p1103) (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104))) p1108 hn471 hn472]
    have hn473 := ref205 v1 v0 p1103 p1104 p1102 p1105
    have hn474 := ref206 v1 v0 p1103 p1104 p1102 p1105
    have hn475 := ref207 v1 v0 p1103 p1104 p1102 p1105
    rw [op_free hm462 hn473 hn474 hn475]
    have hn476 := ref208 v1 v0 p1103 p1104 p1102 p1105
    have hn477 := ref209 v1 v0 p1103 p1104 p1102 p1105
    have hn478 := ref210 v1 v0 p1103 p1104 p1102 p1105
    have hn479 := ref211 v1 v0 p1103 p1104 p1102 p1105
    rw [op_free hn476 hn477 hn478 hn479]
    rw [op_c1 v1 v0 (node (node (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)) p1103) (node (node (node (node p1103 p1103) p1104) (node (node p1102 p1102) p1105)) (node (node p1103 p1103) p1104)))]
  by_cases hm480 : c4 v3 v2
  · obtain ⟨p1109, p1110, ea481, eb482⟩ := c4_elim hm480
    have e483 := (ea481).symm
    subst e483
    have e484 := (eb482).symm
    subst e484
    rw [op_c4 p1109 p1110 hm13 hm410 hm445]
    have hn485 := ref212 p1109 p1110
    have hn486 := ref213 p1109 p1110
    have hn487 := ref214 p1109 p1110
    have hn488 := ref215 p1109 p1110
    rw [op_free hn485 hn486 hn487 hn488]
    have hn489 := ref216 p1109 p1110
    have hn490 := ref217 p1109 p1110
    have hn491 := ref218 p1109 p1110
    have hn492 := ref219 p1109 p1110
    rw [op_free hn489 hn490 hn491 hn492]
    have hn493 := ref220 v0 p1109 p1110
    have hn494 := ref221 v0 p1109 p1110
    have hn495 := ref222 v0 p1109 p1110
    have hn496 := ref223 v0 p1109 p1110
    rw [op_free hn493 hn494 hn495 hn496]
    by_cases hm497 : c1 v1 (node (node v0 v0) (node (node (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))) (node (node p1109 p1109) p1110)) (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110)))))
    · obtain ⟨p1111, p1112, p1113, ea498, eb499⟩ := c1_elim hm497
      have e500 := (ea498).symm
      subst e500
      have e501 := eb499
      subst e501
      rw [op_c1 (node (node v0 v0) (node (node (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))) (node (node p1109 p1109) p1110)) (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))))) p1112 p1113]
      have hn502 := ref224 p1112 v0 p1109 p1110 p1113
      have hn503 := ref225 p1112 v0 p1109 p1110 p1113
      have hn504 := ref226 p1112 v0 p1109 p1110 p1113
      have hn505 := ref227 p1112 v0 p1109 p1110 p1113
      rw [op_free hn502 hn503 hn504 hn505]
      have hn506 := ref228 p1112 v0 p1109 p1110 p1113
      have hn507 := ref229 p1112 v0 p1109 p1110 p1113
      rw [op_c3 p1112 v0 (node (node (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))) (node (node p1109 p1109) p1110)) (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110)))) p1113 hn506 hn507]
    have hn508 := ref230 v1 v0 p1109 p1110
    have hn509 := ref231 v1 v0 p1109 p1110
    have hn510 := ref232 v1 v0 p1109 p1110
    rw [op_free hm497 hn508 hn509 hn510]
    have hn511 := ref233 v1 v0 p1109 p1110
    have hn512 := ref234 v1 v0 p1109 p1110
    have hn513 := ref235 v1 v0 p1109 p1110
    have hn514 := ref236 v1 v0 p1109 p1110
    rw [op_free hn511 hn512 hn513 hn514]
    rw [op_c1 v1 v0 (node (node (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))) (node (node p1109 p1109) p1110)) (node p1109 (node (node (node (node p1109 p1109) p1110) (node (node p1109 p1109) p1110)) (node (node p1109 p1109) p1110))))]
  rw [op_free hm13 hm410 hm445 hm480]
  have hn515 := ref237 v2 v3
  have hn516 := ref238 v2 v3
  have hn517 := ref239 v2 v3
  have hn518 := ref240 v2 v3
  rw [op_free hn515 hn516 hn517 hn518]
  have hn519 := ref241 v2 v3
  have hn520 := ref242 v2 v3
  have hn521 := ref243 v2 v3
  have hn522 := ref244 v2 v3
  rw [op_free hn519 hn520 hn521 hn522]
  have hn523 := ref245 v0 v2 v3
  have hn524 := ref246 v0 v2 v3
  have hn525 := ref247 v0 v2 v3
  have hn526 := ref248 v0 v2 v3
  rw [op_free hn523 hn524 hn525 hn526]
  by_cases hm527 : c1 v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))
  · obtain ⟨p1114, p1115, p1116, ea528, eb529⟩ := c1_elim hm527
    have e530 := (ea528).symm
    subst e530
    have e531 := eb529
    subst e531
    rw [op_c1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) p1115 p1116]
    have hn532 := ref249 p1115 v0 v2 v3 p1116
    have hn533 := ref250 p1115 v0 v2 v3 p1116
    have hn534 := ref251 p1115 v0 v2 v3 p1116
    have hn535 := ref252 p1115 v0 v2 v3 p1116
    rw [op_free hn532 hn533 hn534 hn535]
    have hn536 := ref253 p1115 v0 v2 v3 p1116
    have hn537 := ref254 p1115 v0 v2 v3 p1116
    rw [op_c3 p1115 v0 (node (node v2 (node v3 v2)) v2) p1116 hn536 hn537]
  have hn538 := ref255 v1 v0 v2 v3
  have hn539 := ref256 v1 v0 v2 v3
  have hn540 := ref257 v1 v0 v2 v3
  rw [op_free hm527 hn538 hn539 hn540]
  have hn541 := ref258 v1 v0 v2 v3
  have hn542 := ref259 v1 v0 v2 v3
  have hn543 := ref260 v1 v0 v2 v3
  have hn544 := ref261 v1 v0 v2 v3
  rw [op_free hn541 hn542 hn543 hn544]
  rw [op_c1 v1 v0 (node (node v2 (node v3 v2)) v2)]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop (mop v2 (mop v3 v2)) v2))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*((z*(w*z))*z)))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f (f (f v1 (f (f v0 v0) (f (f v2 (f v3 v2)) v2))) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Acfaa85c6e0

#print axioms MDLab.TM10.Acfaa85c6e0.model
