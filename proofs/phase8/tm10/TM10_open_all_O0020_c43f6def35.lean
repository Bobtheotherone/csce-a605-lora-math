/-!
# A term model for  x = (((((y*y)*z)*(z*x))*y)*y)*y  (3 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Ac43f6def35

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

/-- rule 1:  (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) (node (r (l (l (l a)))) (r (r (l (l a)))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (r (l (l (l a)))), (r (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (node (r (l (l (l (r (l (l (l a)))))))) (r (r (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a))))))))))) (r (r (l (l (r (l (l (l a))))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (l (l (l (l (l (r (l (l (l a))))))))), (r (l (l (l (r (l (l (l a)))))))), (r (r (l (l (r (l (l (l a)))))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) * X0  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (r (l (l (l (r (l (l (l (r (l (l (l a))))))))))))) (r (l (l (r (l (l (l (r (l (l (l a)))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (l (l (l (l (l (r (l (l (l a))))))))), (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))), (r (l (l (l (r (l (l (l (r (l (l (l a)))))))))))), (r (l (l (r (l (l (l (r (l (l (l a))))))))))), (r (l (l (r (l (l (l a))))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 : Tr) : c3 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (r (l (l a)))) else if c2 a b then (l (l (l (l (l (r (l (l (l a))))))))) else if c3 a b then (l (l (l (l (l (r (l (l (l a))))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) X0 = X2 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) X0) : op (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) X0 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) X0) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) X0) : op (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) X0 = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3 X4 X5)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3⟩

attribute [irreducible] op c1 c2 c3

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref4 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref5 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref6 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref7 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref8 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := e2.2
  subst e8
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) v2) (node v2 v3)) v1) v1)) v3) v0) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref19 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := e2.2
  subst e8
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref21 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref25 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref26 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref27 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) v3) (node v3 v4)) v2) v2)) v4) v1) v1)) v2) v0) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := e10.2
  subst e13
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref28 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref29 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref30 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref31 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := e2.2
  subst e8
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref32 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref33 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref34 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref35 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref36 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref37 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref38 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node v3 v3) v4) v5) v3) v3)) v6) v2) v2)) v3) v1) v1)) v2) v0) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := e10.2
  subst e13
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref39 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) v1) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref40 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) v1) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref41 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref42 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node v1 v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := e2.2
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node v1 v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref44 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node v1 v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref45 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node v1 v2)) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := (e3.2).symm
  subst e7
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref46 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node v1 v2)) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref47 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node v1 v2)) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_r (nf_r (nf_l (nf_l hv0))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 p1007 hc1]
    exact (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := eb
    subst e6
    rw [op_c3 v1 p1009 p1010 p1011 p1012 p1013 hc1 hc2]
    exact (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))))
  rw [op_free hc1 hc2 hc3]
  exact nf_mk hv0 hv1 hc1 hc2 hc3

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op (op (op v1 v1) v2) (op v2 v0)) v1) v1) v1) := by
  have hn7 := ref1 v1
  have hn8 := ref2 v1
  have hn9 := ref3 v1
  rw [op_free hn7 hn8 hn9]
  have hn10 := ref4 v1 v2
  have hn11 := ref5 v1 v2
  have hn12 := ref6 v1 v2
  rw [op_free hn10 hn11 hn12]
  by_cases hm13 : c1 v2 v0
  · obtain ⟨p1014, p1015, p1016, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v0 p1015 p1016]
    have hn18 := ref7 v1 v0 p1015 p1016
    have hn19 := ref8 v1 v0 p1015 p1016
    have hn20 := ref9 v1 v0 p1015 p1016
    rw [op_free hn18 hn19 hn20]
    have hn21 := ref10 v1 v0 p1015 p1016
    have hn22 := ref11 v1 v0 p1015 p1016
    have hn23 := ref12 v1 v0 p1015 p1016
    rw [op_free hn21 hn22 hn23]
    have hn24 := ref13 v1 v0 p1015 p1016
    have hn25 := ref14 v1 v0 p1015 p1016
    have hn26 := ref15 v1 v0 p1015 p1016
    rw [op_free hn24 hn25 hn26]
    have hn27 := ref16 v1 v0 p1015 p1016
    rw [op_c2 v1 v0 p1015 p1016 hn27]
  by_cases hm28 : c2 v2 v0
  · obtain ⟨p1017, p1018, p1019, p1020, ea29, eb30⟩ := c2_elim hm28
    have e31 := (ea29).symm
    subst e31
    have e32 := eb30
    subst e32
    rw [op_c2 v0 p1018 p1019 p1020 hm13]
    have hn33 := ref17 v1 v0 p1018 p1019 p1020
    have hn34 := ref18 v1 v0 p1018 p1019 p1020
    have hn35 := ref19 v1 v0 p1018 p1019 p1020
    rw [op_free hn33 hn34 hn35]
    have hn36 := ref20 v1 v0 p1018 p1019 p1020
    have hn37 := ref21 v1 v0 p1018 p1019 p1020
    have hn38 := ref22 v1 v0 p1018 p1019 p1020
    rw [op_free hn36 hn37 hn38]
    have hn39 := ref23 v1 v0 p1018 p1019 p1020
    have hn40 := ref24 v1 v0 p1018 p1019 p1020
    have hn41 := ref25 v1 v0 p1018 p1019 p1020
    rw [op_free hn39 hn40 hn41]
    have hn42 := ref26 v1 v0 p1018 p1019 p1020
    have hn43 := ref27 v1 v0 p1018 p1019 p1020
    rw [op_c3 v1 v0 p1018 p1019 (node p1019 p1020) p1020 hn42 hn43]
  by_cases hm44 : c3 v2 v0
  · obtain ⟨p1021, p1022, p1023, p1024, p1025, p1026, ea45, eb46⟩ := c3_elim hm44
    have e47 := (ea45).symm
    subst e47
    have e48 := eb46
    subst e48
    rw [op_c3 v0 p1022 p1023 p1024 p1025 p1026 hm13 hm28]
    have hn49 := ref28 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn50 := ref29 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn51 := ref30 v1 v0 p1022 p1023 p1024 p1025 p1026
    rw [op_free hn49 hn50 hn51]
    have hn52 := ref31 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn53 := ref32 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn54 := ref33 v1 v0 p1022 p1023 p1024 p1025 p1026
    rw [op_free hn52 hn53 hn54]
    have hn55 := ref34 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn56 := ref35 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn57 := ref36 v1 v0 p1022 p1023 p1024 p1025 p1026
    rw [op_free hn55 hn56 hn57]
    have hn58 := ref37 v1 v0 p1022 p1023 p1024 p1025 p1026
    have hn59 := ref38 v1 v0 p1022 p1023 p1024 p1025 p1026
    rw [op_c3 v1 v0 p1022 (node (node (node (node (node p1023 p1023) p1024) p1025) p1023) p1023) p1026 p1023 hn58 hn59]
  rw [op_free hm13 hm28 hm44]
  have hn60 := ref39 v1 v2 v0
  have hn61 := ref40 v1 v2 v0
  have hn62 := ref41 v1 v2 v0
  rw [op_free hn60 hn61 hn62]
  have hn63 := ref42 v1 v2 v0
  have hn64 := ref43 v1 v2 v0
  have hn65 := ref44 v1 v2 v0
  rw [op_free hn63 hn64 hn65]
  have hn66 := ref45 v1 v2 v0
  have hn67 := ref46 v1 v2 v0
  have hn68 := ref47 v1 v2 v0
  rw [op_free hn66 hn67 hn68]
  rw [op_c1 v1 v2 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop (mop (mop v1 v1) v2) (mop v2 v0)) v1) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (((((y*y)*z)*(z*x))*y)*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f (f (f v1 v1) v2) (f v2 v0)) v1) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Ac43f6def35

#print axioms MDLab.TM10.Ac43f6def35.model
