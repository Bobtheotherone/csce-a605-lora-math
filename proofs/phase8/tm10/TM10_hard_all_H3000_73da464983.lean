/-!
# A term model for  x = ((y*((x*x)*((z*w)*z)))*y)*y  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A73da464983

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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) v2))) v1) v1) := by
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
    have hn18 := ref5 p1015 v3 p1016
    have hn19 := ref6 p1015 v3 p1016
    have hn20 := ref7 p1015 v3 p1016
    have hn21 := ref8 p1015 v3 p1016
    rw [op_free hn18 hn19 hn20 hn21]
    have hn22 := ref9 v0 p1015 v3 p1016
    have hn23 := ref10 v0 p1015 v3 p1016
    have hn24 := ref11 v0 p1015 v3 p1016
    have hn25 := ref12 v0 p1015 v3 p1016
    rw [op_free hn22 hn23 hn24 hn25]
    by_cases hm26 : c1 v1 (node (node v0 v0) (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3)))
    · obtain ⟨p1017, p1018, p1019, ea27, eb28⟩ := c1_elim hm26
      have e29 := (ea27).symm
      subst e29
      have e30 := eb28
      subst e30
      rw [op_c1 (node (node v0 v0) (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3))) p1018 p1019]
      have hn31 := ref13 p1018 v0 p1015 v3 p1016 p1019
      have hn32 := ref14 p1018 v0 p1015 v3 p1016 p1019
      have hn33 := ref15 p1018 v0 p1015 v3 p1016 p1019
      have hn34 := ref16 p1018 v0 p1015 v3 p1016 p1019
      rw [op_free hn31 hn32 hn33 hn34]
      have hn35 := ref17 p1018 v0 p1015 v3 p1016 p1019
      have hn36 := ref18 p1018 v0 p1015 v3 p1016 p1019
      rw [op_c3 p1018 v0 (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3)) p1019 hn35 hn36]
    by_cases hm37 : c2 v1 (node (node v0 v0) (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3)))
    · obtain ⟨p1020, p1021, p1022, p1023, ea38, eb39⟩ := c2_elim hm37
      have e40 := (ea38).symm
      subst e40
      have e41 := Tr.node.inj eb39
      have e42 := e41.1
      subst e42
      have e43 := Tr.node.inj e41.2
      have e44 := (e43.1).symm
      subst e44
      have e45 := Tr.node.inj e43.2
      have e46 := Tr.node.inj e45.1
      have e47 := e46.1
      subst e47
      have e48 := e46.2
      subst e48
      have e49 := Tr.node.inj e45.2
      have e50 := Tr.node.inj e49.1
      have e51 := Tr.node.inj e50.1
      have e52 := (e51.1).symm
      subst e52
      have e53 := e49.2
      subst e53
      rw [op_c2 (node (node (node v0 v0) (node v0 v0)) p1016) (node v0 v0) v0 p1016 hm26]
      have hn54 := ref19 v0 p1016
      have hn55 := ref20 v0 p1016
      have hn56 := ref21 v0 p1016
      have hn57 := ref22 v0 p1016
      rw [op_free hn54 hn55 hn56 hn57]
      have hn58 := ref23 v0 p1016
      rw [op_c2 v0 (node (node (node v0 v0) (node v0 v0)) p1016) v0 (node (node (node v0 v0) (node v0 v0)) p1016) hn58]
    by_cases hm59 : c3 v1 (node (node v0 v0) (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3)))
    · obtain ⟨p1024, p1025, p1026, p1027, ea60, eb61⟩ := c3_elim hm59
      have e62 := (ea60).symm
      subst e62
      have e63 := Tr.node.inj eb61
      have e64 := Tr.node.inj e63.1
      have e65 := (e64.1).symm
      subst e65
      have e66 := Tr.node.inj e64.2
      have e67 := Tr.node.inj e66.1
      have e68 := (e67.1).symm
      subst e68
      have e69 := e66.2
      subst e69
      have e70 := Tr.node.inj e63.2
      have e71 := (e70.1).symm
      subst e71
      have e72 := e70.2
      subst e72
      rw [op_c3 p1024 p1024 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3) (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3) hm26 hm37]
      have hn73 := ref24 p1024 v3 p1016
      have hn74 := ref25 p1024 v3 p1016
      have hn75 := ref26 p1024 v3 p1016
      have hn76 := ref27 p1024 v3 p1016
      rw [op_free hn73 hn74 hn75 hn76]
      have hn77 := ref28 p1024 v3 p1016
      have hn78 := ref29 p1024 v3 p1016
      have hn79 := ref30 p1024 v3 p1016
      rw [op_c4 p1024 (node (node v3 (node (node (node p1024 p1024) (node p1024 p1024)) p1016)) v3) hn77 hn78 hn79]
    have hn80 := ref31 v1 v0 p1015 v3 p1016
    rw [op_free hm26 hm37 hm59 hn80]
    have hn81 := ref32 v1 v0 p1015 v3 p1016
    have hn82 := ref33 v1 v0 p1015 v3 p1016
    have hn83 := ref34 v1 v0 p1015 v3 p1016
    have hn84 := ref35 v1 v0 p1015 v3 p1016
    rw [op_free hn81 hn82 hn83 hn84]
    rw [op_c1 v1 v0 (node p1015 (node (node v3 (node (node p1015 p1015) p1016)) v3))]
  by_cases hm85 : c2 v2 v3
  · obtain ⟨p1028, p1029, p1030, p1031, ea86, eb87⟩ := c2_elim hm85
    have e88 := (ea86).symm
    subst e88
    have e89 := (eb87).symm
    subst e89
    rw [op_c2 p1028 p1029 p1030 p1031 hm13]
    have hn90 := ref36 p1030 p1028 p1029 p1031
    have hn91 := ref37 p1030 p1028 p1029 p1031
    have hn92 := ref38 p1030 p1028 p1029 p1031
    have hn93 := ref39 p1030 p1028 p1029 p1031
    rw [op_free hn90 hn91 hn92 hn93]
    have hn94 := ref40 v0 p1030 p1028 p1029 p1031
    have hn95 := ref41 v0 p1030 p1028 p1029 p1031
    have hn96 := ref42 v0 p1030 p1028 p1029 p1031
    have hn97 := ref43 v0 p1030 p1028 p1029 p1031
    rw [op_free hn94 hn95 hn96 hn97]
    by_cases hm98 : c1 v1 (node (node v0 v0) (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))))
    · obtain ⟨p1032, p1033, p1034, ea99, eb100⟩ := c1_elim hm98
      have e101 := (ea99).symm
      subst e101
      have e102 := eb100
      subst e102
      rw [op_c1 (node (node v0 v0) (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))) p1033 p1034]
      have hn103 := ref44 p1033 v0 p1030 p1028 p1029 p1031 p1034
      have hn104 := ref45 p1033 v0 p1030 p1028 p1029 p1031 p1034
      have hn105 := ref46 p1033 v0 p1030 p1028 p1029 p1031 p1034
      have hn106 := ref47 p1033 v0 p1030 p1028 p1029 p1031 p1034
      rw [op_free hn103 hn104 hn105 hn106]
      have hn107 := ref48 p1033 v0 p1030 p1028 p1029 p1031 p1034
      have hn108 := ref49 p1033 v0 p1030 p1028 p1029 p1031 p1034
      rw [op_c3 p1033 v0 (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))) p1034 hn107 hn108]
    by_cases hm109 : c2 v1 (node (node v0 v0) (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))))
    · obtain ⟨p1035, p1036, p1037, p1038, ea110, eb111⟩ := c2_elim hm109
      have e112 := (ea110).symm
      subst e112
      have e113 := Tr.node.inj eb111
      have e114 := e113.1
      subst e114
      have e115 := Tr.node.inj e113.2
      have e116 := (e115.1).symm
      subst e116
      have e117 := Tr.node.inj e115.2
      have e118 := (e117.1).symm
      subst e118
      have e119 := Tr.node.inj e117.2
      have e120 := (e119.1).symm
      subst e120
      have e121 := e119.2
      subst e121
      rw [op_c2 p1035 (node v0 v0) p1037 (node (node (node p1037 p1037) (node p1037 p1037)) (node (node (node p1035 p1035) (node p1035 p1035)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1031))) hm98]
      have hn122 := ref50 p1037 p1035 v0 p1031
      have hn123 := ref51 p1037 p1035 v0 p1031
      have hn124 := ref52 p1037 p1035 v0 p1031
      have hn125 := ref53 p1037 p1035 v0 p1031
      rw [op_free hn122 hn123 hn124 hn125]
      have hn126 := ref54 p1037 p1035 v0 p1031
      rw [op_c2 p1037 p1035 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node p1037 p1037) (node p1037 p1037)) (node (node (node p1035 p1035) (node p1035 p1035)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1031)))) hn126]
    by_cases hm127 : c3 v1 (node (node v0 v0) (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))))
    · obtain ⟨p1039, p1040, p1041, p1042, ea128, eb129⟩ := c3_elim hm127
      have e130 := (ea128).symm
      subst e130
      have e131 := Tr.node.inj eb129
      have e132 := Tr.node.inj e131.1
      have e133 := (e132.1).symm
      subst e133
      have e134 := Tr.node.inj e132.2
      have e135 := Tr.node.inj e134.1
      have e136 := (e135.1).symm
      subst e136
      have e137 := e134.2
      subst e137
      have e138 := Tr.node.inj e131.2
      have e139 := (e138.1).symm
      subst e139
      have e140 := e138.2
      subst e140
      rw [op_c3 p1039 p1039 (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))) hm98 hm109]
      have hn141 := ref55 p1039 p1028 p1029 p1031
      have hn142 := ref56 p1039 p1028 p1029 p1031
      have hn143 := ref57 p1039 p1028 p1029 p1031
      have hn144 := ref58 p1039 p1028 p1029 p1031
      rw [op_free hn141 hn142 hn143 hn144]
      have hn145 := ref59 p1039 p1028 p1029 p1031
      by_cases hm146 : c2 (node p1039 (node p1039 (node (node (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))) (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))) (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))))) (node p1039 (node (node (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031)))))) (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))) (node (node p1039 p1039) (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))))
      · obtain ⟨p1043, p1044, p1045, p1046, ea147, eb148⟩ := c2_elim hm146
        have e149 := Tr.node.inj ea147
        have e150 := e149.1
        subst e150
        have e151 := Tr.node.inj e149.2
        have e152 := e151.1
        subst e152
        have e153 := Tr.node.inj e151.2
        have e154 := Tr.node.inj e153.1
        have e155 := e154.1
        subst e155
        have e156 := Tr.node.inj e153.2
        have e157 := Tr.node.inj e156.2
        have e158 := (e157.1).symm
        subst e158
        have e159 := e157.2
        subst e159
        rw [op_c2 p1039 p1039 (node (node p1039 p1039) (node (node p1039 p1039) (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1029 p1029) p1031)))))) (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1029 p1029) p1031)))) hn145]
      have hn160 := ref60 p1039 p1028 p1029 p1031
      rw [op_c4 p1039 (node p1028 (node p1029 (node (node (node p1039 p1039) (node p1039 p1039)) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))) hn145 hm146 hn160]
    have hn161 := ref61 v1 v0 p1030 p1028 p1029 p1031
    rw [op_free hm98 hm109 hm127 hn161]
    have hn162 := ref62 v1 v0 p1030 p1028 p1029 p1031
    have hn163 := ref63 v1 v0 p1030 p1028 p1029 p1031
    have hn164 := ref64 v1 v0 p1030 p1028 p1029 p1031
    have hn165 := ref65 v1 v0 p1030 p1028 p1029 p1031
    rw [op_free hn162 hn163 hn164 hn165]
    rw [op_c1 v1 v0 (node p1030 (node p1028 (node p1029 (node (node p1030 p1030) (node (node p1028 p1028) (node (node p1029 p1029) p1031))))))]
  by_cases hm166 : c3 v2 v3
  · obtain ⟨p1047, p1048, p1049, p1050, ea167, eb168⟩ := c3_elim hm166
    have e169 := (ea167).symm
    subst e169
    have e170 := (eb168).symm
    subst e170
    rw [op_c3 p1047 p1048 p1049 p1050 hm13 hm85]
    have hn171 := ref66 p1048 p1047 p1049 p1050
    have hn172 := ref67 p1048 p1047 p1049 p1050
    have hn173 := ref68 p1048 p1047 p1049 p1050
    have hn174 := ref69 p1048 p1047 p1049 p1050
    rw [op_free hn171 hn172 hn173 hn174]
    have hn175 := ref70 v0 p1048 p1047 p1049 p1050
    have hn176 := ref71 v0 p1048 p1047 p1049 p1050
    have hn177 := ref72 v0 p1048 p1047 p1049 p1050
    have hn178 := ref73 v0 p1048 p1047 p1049 p1050
    rw [op_free hn175 hn176 hn177 hn178]
    by_cases hm179 : c1 v1 (node (node v0 v0) (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049)))))
    · obtain ⟨p1051, p1052, p1053, ea180, eb181⟩ := c1_elim hm179
      have e182 := (ea180).symm
      subst e182
      have e183 := eb181
      subst e183
      rw [op_c1 (node (node v0 v0) (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049))))) p1052 p1053]
      have hn184 := ref74 p1052 v0 p1048 p1047 p1049 p1050 p1053
      have hn185 := ref75 p1052 v0 p1048 p1047 p1049 p1050 p1053
      have hn186 := ref76 p1052 v0 p1048 p1047 p1049 p1050 p1053
      have hn187 := ref77 p1052 v0 p1048 p1047 p1049 p1050 p1053
      rw [op_free hn184 hn185 hn186 hn187]
      have hn188 := ref78 p1052 v0 p1048 p1047 p1049 p1050 p1053
      have hn189 := ref79 p1052 v0 p1048 p1047 p1049 p1050 p1053
      rw [op_c3 p1052 v0 (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049)))) p1053 hn188 hn189]
    by_cases hm190 : c2 v1 (node (node v0 v0) (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049)))))
    · obtain ⟨p1054, p1055, p1056, p1057, ea191, eb192⟩ := c2_elim hm190
      have e193 := (ea191).symm
      subst e193
      have e194 := Tr.node.inj eb192
      have e195 := e194.1
      subst e195
      have e196 := Tr.node.inj e194.2
      have e197 := (e196.1).symm
      subst e197
      have e198 := Tr.node.inj e196.2
      have e199 := (e198.1).symm
      subst e199
      have e200 := Tr.node.inj e198.2
      have e201 := Tr.node.inj e200.1
      have e202 := Tr.node.inj e201.1
      have e203 := e202.1
      subst e203
      have e204 := (e202.2).symm
      subst e204
      have e205 := Tr.node.inj e201.2
      have e206 := Tr.node.inj e205.1
      have e207 := Tr.node.inj e206.1
      have e208 := e207.1
      subst e208
      have e209 := (e205.2).symm
      subst e209
      have e210 := e200.2
      subst e210
      rw [op_c2 p1054 (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) p1054 (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) hm179]
      have hn211 := ref80 p1054
      have hn212 := ref81 p1054
      have hn213 := ref82 p1054
      have hn214 := ref83 p1054
      rw [op_free hn211 hn212 hn213 hn214]
      have hn215 := ref84 p1054
      rw [op_c2 p1054 p1054 (node (node p1054 p1054) (node p1054 p1054)) (node (node (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054))) (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054)))) (node (node (node p1054 p1054) (node p1054 p1054)) (node (node p1054 p1054) (node p1054 p1054)))) hn215]
    by_cases hm216 : c3 v1 (node (node v0 v0) (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049)))))
    · obtain ⟨p1058, p1059, p1060, p1061, ea217, eb218⟩ := c3_elim hm216
      have e219 := (ea217).symm
      subst e219
      have e220 := Tr.node.inj eb218
      have e221 := Tr.node.inj e220.1
      have e222 := (e221.1).symm
      subst e222
      have e223 := Tr.node.inj e221.2
      have e224 := Tr.node.inj e223.1
      have e225 := (e224.1).symm
      subst e225
      have e226 := e223.2
      subst e226
      have e227 := Tr.node.inj e220.2
      have e228 := (e227.1).symm
      subst e228
      have e229 := e227.2
      subst e229
      rw [op_c3 p1058 p1058 (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))) hm179 hm190]
      have hn230 := ref85 p1058 p1047 p1049 p1050
      have hn231 := ref86 p1058 p1047 p1049 p1050
      have hn232 := ref87 p1058 p1047 p1049 p1050
      have hn233 := ref88 p1058 p1047 p1049 p1050
      rw [op_free hn230 hn231 hn232 hn233]
      have hn234 := ref89 p1058 p1047 p1049 p1050
      by_cases hm235 : c2 (node p1058 (node p1058 (node (node (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049)))) (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))))) (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))))))) (node p1058 (node (node (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049)))) (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))))) (node (node p1058 p1058) (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))))))
      · obtain ⟨p1062, p1063, p1064, p1065, ea236, eb237⟩ := c2_elim hm235
        have e238 := Tr.node.inj ea236
        have e239 := e238.1
        subst e239
        have e240 := Tr.node.inj e238.2
        have e241 := e240.1
        subst e241
        have e242 := Tr.node.inj e240.2
        have e243 := Tr.node.inj e242.1
        have e244 := e243.1
        subst e244
        have e245 := Tr.node.inj e242.2
        have e246 := Tr.node.inj e245.2
        have e247 := (e246.1).symm
        subst e247
        have e248 := e246.2
        subst e248
        rw [op_c2 p1058 p1058 (node (node p1058 p1058) (node (node p1058 p1058) (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node (node p1058 p1058) (node p1058 p1058)) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049)))) (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node (node p1058 p1058) (node p1058 p1058)) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049)) hn234]
      have hn249 := ref90 p1058 p1047 p1049 p1050
      rw [op_c4 p1058 (node p1047 (node (node (node (node (node p1058 p1058) (node p1058 p1058)) p1049) (node (node p1047 p1047) p1050)) (node (node (node p1058 p1058) (node p1058 p1058)) p1049))) hn234 hm235 hn249]
    have hn250 := ref91 v1 v0 p1048 p1047 p1049 p1050
    rw [op_free hm179 hm190 hm216 hn250]
    have hn251 := ref92 v1 v0 p1048 p1047 p1049 p1050
    have hn252 := ref93 v1 v0 p1048 p1047 p1049 p1050
    have hn253 := ref94 v1 v0 p1048 p1047 p1049 p1050
    have hn254 := ref95 v1 v0 p1048 p1047 p1049 p1050
    rw [op_free hn251 hn252 hn253 hn254]
    rw [op_c1 v1 v0 (node p1048 (node p1047 (node (node (node (node p1048 p1048) p1049) (node (node p1047 p1047) p1050)) (node (node p1048 p1048) p1049))))]
  by_cases hm255 : c4 v2 v3
  · obtain ⟨p1066, p1067, ea256, eb257⟩ := c4_elim hm255
    have e258 := (ea256).symm
    subst e258
    have e259 := (eb257).symm
    subst e259
    rw [op_c4 p1066 p1067 hm13 hm85 hm166]
    have hn260 := ref96 p1066 p1067
    have hn261 := ref97 p1066 p1067
    have hn262 := ref98 p1066 p1067
    have hn263 := ref99 p1066 p1067
    rw [op_free hn260 hn261 hn262 hn263]
    have hn264 := ref100 v0 p1066 p1067
    have hn265 := ref101 v0 p1066 p1067
    have hn266 := ref102 v0 p1066 p1067
    have hn267 := ref103 v0 p1066 p1067
    rw [op_free hn264 hn265 hn266 hn267]
    by_cases hm268 : c1 v1 (node (node v0 v0) (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067))))))
    · obtain ⟨p1068, p1069, p1070, ea269, eb270⟩ := c1_elim hm268
      have e271 := (ea269).symm
      subst e271
      have e272 := eb270
      subst e272
      rw [op_c1 (node (node v0 v0) (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067)))))) p1069 p1070]
      have hn273 := ref104 p1069 v0 p1066 p1067 p1070
      have hn274 := ref105 p1069 v0 p1066 p1067 p1070
      have hn275 := ref106 p1069 v0 p1066 p1067 p1070
      have hn276 := ref107 p1069 v0 p1066 p1067 p1070
      rw [op_free hn273 hn274 hn275 hn276]
      have hn277 := ref108 p1069 v0 p1066 p1067 p1070
      have hn278 := ref109 p1069 v0 p1066 p1067 p1070
      rw [op_c3 p1069 v0 (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067))))) p1070 hn277 hn278]
    by_cases hm279 : c2 v1 (node (node v0 v0) (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067))))))
    · obtain ⟨p1071, p1072, p1073, p1074, ea280, eb281⟩ := c2_elim hm279
      have e282 := (ea280).symm
      subst e282
      have e283 := Tr.node.inj eb281
      have e284 := e283.1
      subst e284
      have e285 := Tr.node.inj e283.2
      have e286 := Tr.node.inj e285.1
      have e287 := e286.1
      subst e287
      have e288 := (e286.2).symm
      subst e288
      have e289 := Tr.node.inj e285.2
      have e290 := (e289.1).symm
      subst e290
      have e291 := Tr.node.inj e289.2
      have e292 := Tr.node.inj e291.1
      have e293 := (e292.1).symm
      subst e293
      have e294 := e291.2
      subst e294
      rw [op_c2 (node v0 v0) (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) hm268]
      have hn295 := ref110 v0
      have hn296 := ref111 v0
      have hn297 := ref112 v0
      have hn298 := ref113 v0
      rw [op_free hn295 hn296 hn297 hn298]
      have hn299 := ref114 v0
      rw [op_c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node v0 v0) v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))) hn299]
    by_cases hm300 : c3 v1 (node (node v0 v0) (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067))))))
    · obtain ⟨p1075, p1076, p1077, p1078, ea301, eb302⟩ := c3_elim hm300
      have e303 := (ea301).symm
      subst e303
      have e304 := Tr.node.inj eb302
      have e305 := Tr.node.inj e304.1
      have e306 := (e305.1).symm
      subst e306
      have e307 := Tr.node.inj e305.2
      have e308 := Tr.node.inj e307.1
      have e309 := (e308.1).symm
      subst e309
      have e310 := e307.2
      subst e310
      have e311 := Tr.node.inj e304.2
      have e312 := Tr.node.inj e311.1
      have e313 := e312.1
      subst e313
      have e314 := (e312.2).symm
      subst e314
      have e315 := e311.2
      subst e315
      rw [op_c3 (node p1066 p1066) (node p1066 p1066) (node p1066 (node p1066 (node (node (node (node p1066 p1066) (node p1066 p1066)) (node (node p1066 p1066) (node p1066 p1066))) (node (node p1066 p1066) (node p1066 p1066))))) (node p1066 (node p1066 (node (node (node (node p1066 p1066) (node p1066 p1066)) (node (node p1066 p1066) (node p1066 p1066))) (node (node p1066 p1066) (node p1066 p1066))))) hm268 hm279]
      have hn316 := ref115 p1066
      have hn317 := ref116 p1066
      have hn318 := ref117 p1066
      have hn319 := ref118 p1066
      rw [op_free hn316 hn317 hn318 hn319]
      have hn320 := ref119 p1066
      have hn321 := ref120 p1066
      have hn322 := ref121 p1066
      rw [op_c4 (node p1066 p1066) (node p1066 (node p1066 (node (node (node (node p1066 p1066) (node p1066 p1066)) (node (node p1066 p1066) (node p1066 p1066))) (node (node p1066 p1066) (node p1066 p1066))))) hn320 hn321 hn322]
    have hn323 := ref122 v1 v0 p1066 p1067
    rw [op_free hm268 hm279 hm300 hn323]
    have hn324 := ref123 v1 v0 p1066 p1067
    have hn325 := ref124 v1 v0 p1066 p1067
    have hn326 := ref125 v1 v0 p1066 p1067
    have hn327 := ref126 v1 v0 p1066 p1067
    rw [op_free hn324 hn325 hn326 hn327]
    rw [op_c1 v1 v0 (node (node (node p1066 p1066) p1067) (node p1066 (node p1066 (node (node (node (node p1066 p1066) p1067) (node (node p1066 p1066) p1067)) (node (node p1066 p1066) p1067)))))]
  rw [op_free hm13 hm85 hm166 hm255]
  have hn328 := ref127 v2 v3
  have hn329 := ref128 v2 v3
  have hn330 := ref129 v2 v3
  have hn331 := ref130 v2 v3
  rw [op_free hn328 hn329 hn330 hn331]
  have hn332 := ref131 v0 v2 v3
  have hn333 := ref132 v0 v2 v3
  have hn334 := ref133 v0 v2 v3
  have hn335 := ref134 v0 v2 v3
  rw [op_free hn332 hn333 hn334 hn335]
  by_cases hm336 : c1 v1 (node (node v0 v0) (node (node v2 v3) v2))
  · obtain ⟨p1079, p1080, p1081, ea337, eb338⟩ := c1_elim hm336
    have e339 := (ea337).symm
    subst e339
    have e340 := eb338
    subst e340
    rw [op_c1 (node (node v0 v0) (node (node v2 v3) v2)) p1080 p1081]
    have hn341 := ref135 p1080 v0 v2 v3 p1081
    have hn342 := ref136 p1080 v0 v2 v3 p1081
    have hn343 := ref137 p1080 v0 v2 v3 p1081
    have hn344 := ref138 p1080 v0 v2 v3 p1081
    rw [op_free hn341 hn342 hn343 hn344]
    have hn345 := ref139 p1080 v0 v2 v3 p1081
    have hn346 := ref140 p1080 v0 v2 v3 p1081
    rw [op_c3 p1080 v0 (node (node v2 v3) v2) p1081 hn345 hn346]
  by_cases hm347 : c2 v1 (node (node v0 v0) (node (node v2 v3) v2))
  · obtain ⟨p1082, p1083, p1084, p1085, ea348, eb349⟩ := c2_elim hm347
    have e350 := (ea348).symm
    subst e350
    have e351 := Tr.node.inj eb349
    have e352 := e351.1
    subst e352
    have e353 := Tr.node.inj e351.2
    have e354 := Tr.node.inj e353.1
    have e355 := e354.1
    subst e355
    have e356 := (e354.2).symm
    subst e356
    have e357 := (e353.2).symm
    subst e357
    rw [op_c2 p1082 (node v0 v0) (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)) p1085 hm336]
    have hn358 := ref141 p1082 v0 p1085
    have hn359 := ref142 p1082 v0 p1085
    have hn360 := ref143 p1082 v0 p1085
    have hn361 := ref144 p1082 v0 p1085
    rw [op_free hn358 hn359 hn360 hn361]
    have hn362 := ref145 p1082 v0 p1085
    rw [op_c2 (node (node p1082 p1082) (node (node (node v0 v0) (node v0 v0)) p1085)) p1082 v0 (node (node (node v0 v0) (node v0 v0)) p1085) hn362]
  by_cases hm363 : c3 v1 (node (node v0 v0) (node (node v2 v3) v2))
  · obtain ⟨p1086, p1087, p1088, p1089, ea364, eb365⟩ := c3_elim hm363
    have e366 := (ea364).symm
    subst e366
    have e367 := Tr.node.inj eb365
    have e368 := Tr.node.inj e367.1
    have e369 := (e368.1).symm
    subst e369
    have e370 := Tr.node.inj e368.2
    have e371 := Tr.node.inj e370.1
    have e372 := (e371.1).symm
    subst e372
    have e373 := e370.2
    subst e373
    have e374 := Tr.node.inj e367.2
    have e375 := Tr.node.inj e374.1
    have e376 := e375.1
    subst e376
    have e377 := (e375.2).symm
    subst e377
    have e378 := e374.2
    subst e378
    rw [op_c3 v2 v2 v2 v2 hm336 hm347]
    have hn379 := ref146 v2
    have hn380 := ref147 v2
    have hn381 := ref148 v2
    have hn382 := ref149 v2
    rw [op_free hn379 hn380 hn381 hn382]
    have hn383 := ref150 v2
    have hn384 := ref151 v2
    have hn385 := ref152 v2
    rw [op_c4 v2 v2 hn383 hn384 hn385]
  by_cases hm386 : c4 v1 (node (node v0 v0) (node (node v2 v3) v2))
  · obtain ⟨p1090, p1091, ea387, eb388⟩ := c4_elim hm386
    have e389 := (ea387).symm
    subst e389
    have e390 := Tr.node.inj eb388
    have e391 := e390.1
    subst e391
    have e392 := Tr.node.inj e390.2
    have e393 := Tr.node.inj e392.1
    have e394 := (e393.1).symm
    subst e394
    have e395 := (e393.2).symm
    subst e395
    rw [op_c4 (node v0 v0) p1091 hm336 hm347 hm363]
    have hn396 := ref153 v0 p1091
    have hn397 := ref154 v0 p1091
    have hn398 := ref155 v0 p1091
    have hn399 := ref156 v0 p1091
    rw [op_free hn396 hn397 hn398 hn399]
    have hn400 := ref157 v0 p1091
    rw [op_c2 (node (node (node v0 v0) (node v0 v0)) p1091) (node v0 v0) v0 p1091 hn400]
  rw [op_free hm336 hm347 hm363 hm386]
  have hn401 := ref158 v1 v0 v2 v3
  have hn402 := ref159 v1 v0 v2 v3
  have hn403 := ref160 v1 v0 v2 v3
  have hn404 := ref161 v1 v0 v2 v3
  rw [op_free hn401 hn402 hn403 hn404]
  rw [op_c1 v1 v0 (node (node v2 v3) v2)]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop (mop v2 v3) v2))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*((z*w)*z)))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f (f (f v1 (f (f v0 v0) (f (f v2 v3) v2))) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A73da464983

#print axioms MDLab.TM10.A73da464983.model
