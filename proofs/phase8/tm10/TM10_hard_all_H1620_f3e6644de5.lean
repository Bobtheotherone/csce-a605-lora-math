/-!
# A term model for  x = ((y*((x*x)*((z*w)*(z*x))))*y)*y  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Af3e6644de5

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

theorem ref5 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref7 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref8 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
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

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2)))) (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2)))) (node (node (node (node v1 v1) (node v2 v2)) (node (node v0 v0) v3)) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref15 (v0 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref16 (v0 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref17 (v0 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref18 (v0 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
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

theorem ref20 (v0 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref21 (v0 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref22 (v0 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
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

theorem ref23 (v0 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref24 (v0 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref25 (v0 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref26 (v0 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0))))) (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 v2)) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 v2))) v0 := by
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

theorem ref29 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 v2))) v0 := by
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
  have e12 := Tr.node.inj eb
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 v2))) v0 := by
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

theorem ref31 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 v2))) v0 := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v2)) v0) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v2)) v0) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v2)) v0) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v0 v0) v2)) v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v0 v0) v2)) v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v0 v0) v2)) v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v0 v0) v2)) v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node (node v2 (node (node v1 v1) v3)) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node (node v2 (node (node v1 v1) v3)) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node (node v2 (node (node v1 v1) v3)) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node (node v2 (node (node v1 v1) v3)) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref44 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref45 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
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

theorem ref46 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref47 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))))) (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref48 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))))) (node (node (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) (node (node v0 v0) v5)) (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) := by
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
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1))) := by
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
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) v0 := by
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

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) v0 := by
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node (node v3 (node (node v2 v2) v4)) v3) v1)))) v0 := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref57 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v1 v1) := by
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

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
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

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) (node (node v0 v0) v5)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) := by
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
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) v0 := by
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

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) v0 := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) v0 := by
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
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node v2 v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref74 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4 := by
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

theorem ref75 (v0 v1 v2 v3 v4 : Tr) (hn : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) : ¬ c4 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4 := by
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
  have e10 := (eb).symm
  subst e10
  exact hn (c2_intro v0 v0 (node (node v0 v0) (node (node v0 v0) v3)) v3)

theorem ref76 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref77 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref78 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.r _ _))))))))

theorem ref79 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 (node v2 (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) v3))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref80 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4))))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref81 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4))))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref82 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4))))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 (node v3 (node (node v1 v1) (node (node v2 v2) (node (node v3 v3) v4))))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref85 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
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

theorem ref87 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref89 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) := by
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

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) v0 := by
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

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) v0 := by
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

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref96 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node v4 (node (node v2 v2) (node (node v3 v3) (node (node v4 v4) v5))))) v1)))) v0 := by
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
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref97 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v0 v0) := by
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

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v0 v0) := by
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

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node v0 v0) := by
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

theorem ref103 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref104 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref105 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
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

theorem ref106 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) (node (node v0 v0) v5)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) := by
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
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) v0 := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) v0 := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) v0 := by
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
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node v1 v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref116 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref117 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref118 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref119 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) v4) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref120 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 (node (node (node (node v0 v0) v2) (node (node v1 v1) v3)) (node (node v0 v0) v2))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref121 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref122 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref123 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref124 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node v1 (node (node v2 (node (node (node (node v1 v1) v3) (node (node v2 v2) v4)) (node (node v1 v1) v3))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref125 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref126 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref127 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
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

theorem ref128 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref129 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref130 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))))) (node (node (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) (node (node v0 v0) v6)) (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref131 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) := by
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
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref132 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) := by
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
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref133 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1))) := by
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
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref134 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) v0 := by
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

theorem ref135 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) v0 := by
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
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref136 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref137 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 (node (node v3 (node (node (node (node v2 v2) v4) (node (node v3 v3) v5)) (node (node v2 v2) v4))) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref138 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref139 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  have e10 := (eb).symm
  subst e10
  exact hn (c2_intro v0 v0 (node (node v0 v0) (node (node v0 v0) p1504)) p1504)

theorem ref140 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref141 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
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

theorem ref142 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref143 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref144 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref145 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref146 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref147 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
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

theorem ref148 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref149 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))))) (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref150 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))))) (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) (node (node v0 v0) v3)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref151 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) := by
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
  have e11 := Tr.node.inj e8.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref152 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref153 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref154 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) v0 := by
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

theorem ref155 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  have e12 := Tr.node.inj e9.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref156 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) v0 := by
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref157 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 v1) v2) (node (node v1 v1) v2)))) v0 := by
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

theorem ref158 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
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

theorem ref159 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref160 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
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
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref161 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) v1) (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref163 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref164 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref165 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref167 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref168 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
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

theorem ref169 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref171 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))))) (node (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref172 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) := by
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
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) := by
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
  have e12 := (e10.2).symm
  subst e12
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1))) := by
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

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) v0 := by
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

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) v0 := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref178 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 (node v2 (node (node (node (node v2 v2) v3) (node (node v2 v2) v3)) (node (node v2 v2) v3)))) v1)))) v0 := by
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

theorem ref179 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref180 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref181 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref182 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref183 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref184 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref185 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref186 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v0 (node (node v1 v1) v2)) v0) v3) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref187 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref188 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref189 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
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

theorem ref190 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref191 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)))) (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref192 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)))) (node (node (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) (node (node v0 v0) v5)) (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref193 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) := by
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
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref194 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref195 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref196 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref197 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))))) (node v1 (node (node v0 v0) (node (node (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0) (node (node v0 (node (node (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) v3)) v0)) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref198 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) := by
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
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref199 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2)) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref200 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) v0 := by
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

theorem ref201 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref202 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) v0 := by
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
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref203 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node (node (node v1 (node (node v2 v2) v3)) v1) v4) v2))) v0 := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref204 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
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

theorem ref205 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref206 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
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

theorem ref207 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref208 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref209 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref210 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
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

theorem ref211 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref212 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1))) (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref213 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1))) (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref214 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref215 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref216 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref217 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) v0 := by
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

theorem ref218 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref219 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) v0 := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref220 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3)))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) (node (node (node v1 v1) (node v1 v1)) v3))))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref221 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref222 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref223 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) v3))))) v4) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref224 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) v1) := by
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

theorem ref225 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3)))) (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) (node (node (node v2 (node v0 (node (node v1 v1) (node (node v2 v2) (node (node v0 v0) v3))))) v4) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref228 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref229 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref230 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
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

theorem ref231 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref232 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref233 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)))) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) (node (node v0 v0) v6)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref234 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref235 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref236 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2)) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref237 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) v0 := by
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

theorem ref238 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref239 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) v0 := by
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref240 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4)))) (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) (node (node (node v3 (node v1 (node (node v2 v2) (node (node v3 v3) (node (node v1 v1) v4))))) v5) v2))) v0 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref241 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref242 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref243 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref244 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node (node v0 v0) v1) := by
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

theorem ref245 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref246 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref247 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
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

theorem ref248 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref249 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref250 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) (node (node v0 v0) v3)) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))))

theorem ref251 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref252 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) := by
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref253 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref254 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) v0 := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref255 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref256 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) v0 := by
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
  have e11 := e10.1
  subst e11
  have e12 := e9.2
  subst e12
  have e13 := Tr.node.inj e3.2
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref257 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node (node v1 v1) v2))) v0 := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref258 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref259 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref260 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) v4) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref261 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) v0) := by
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

theorem ref262 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref263 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) v0) := by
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

theorem ref264 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1)) (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) (node (node (node v2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node v0 v0) v1))) v4) v0) := by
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

theorem ref265 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref266 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref267 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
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

theorem ref268 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref269 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref270 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)))) (node (node (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) (node (node v0 v0) v6)) (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref271 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref272 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) := by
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
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref273 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1)) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref274 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) v0 := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref275 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref276 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) v0 := by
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

theorem ref277 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2)) (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) (node (node (node v3 (node (node (node (node v1 v1) v2) (node (node v3 v3) v4)) (node (node v1 v1) v2))) v5) v1))) v0 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref278 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref279 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))))

theorem ref280 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref281 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref282 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1)) := by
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

theorem ref283 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref284 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref285 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node (node (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) v2) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref286 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref287 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref288 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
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

theorem ref289 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref290 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))))) (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref291 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))))) (node (node (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) (node (node v0 v0) v4)) (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref292 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref293 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref294 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2))) := by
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
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref295 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) v0 := by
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

theorem ref296 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref297 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) v0 := by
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref298 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2))) (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) (node (node (node v1 (node v1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v2)) (node (node v1 v1) v2)))) v3) (node (node v1 v1) v2)))) v0 := by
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

theorem ref299 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v0 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref300 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2)))) v0 := by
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

theorem ref301 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref302 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2)))) v0 := by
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

theorem ref303 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2))) (node (node v0 v0) (node (node v1 v1) (node (node v1 v1) v2)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref304 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref305 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref306 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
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

theorem ref307 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref308 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1))) (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref309 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1))) (node (node (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) (node (node v0 v0) v4)) (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref310 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref311 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref312 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref313 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) v0 := by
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

theorem ref314 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref315 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) v0 := by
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
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref316 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3))) (node (node v1 v1) (node (node v2 v2) (node (node v2 v2) v3)))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref317 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v0 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref318 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v2) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref319 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v2) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref320 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v2) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref321 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v2) (node v1 v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref322 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref323 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref324 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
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

theorem ref325 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref326 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1))))) (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref327 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1))))) (node (node (node (node v1 v1) (node (node v2 v3) (node v2 v1))) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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

theorem ref328 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1))) := by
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
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref329 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1))) := by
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
  have e12 := (e10.2).symm
  subst e12
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref330 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1))) := by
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

theorem ref331 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) v0 := by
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

theorem ref332 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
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
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref333 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) v0 := by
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
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref334 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v3) (node v2 v1)))) v0 := by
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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) (op v2 v0)))) v1) v1) := by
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
    by_cases hm18 : c1 (node (node v3 (node (node p1015 p1015) p1016)) v3) v0
    · obtain ⟨p1017, p1018, p1019, ea19, eb20⟩ := c1_elim hm18
      have e21 := Tr.node.inj ea19
      have e22 := Tr.node.inj e21.1
      have e23 := e22.1
      subst e23
      have e24 := Tr.node.inj e22.2
      have e25 := Tr.node.inj e24.1
      have e26 := e25.1
      subst e26
      have e27 := e24.2
      subst e27
      have e28 := eb20
      subst e28
      rw [op_c1 v0 p1015 p1016]
      rw [op_free (nf_c1 (nf_l (nf_r (nf_l hv2)))) (nf_c2 (nf_l (nf_r (nf_l hv2)))) (nf_c3 (nf_l (nf_r (nf_l hv2)))) (nf_c4 (nf_l (nf_r (nf_l hv2))))]
      have hn29 := ref5 v0 p1015
      have hn30 := ref6 v0 p1015
      have hn31 := ref7 v0 p1015
      have hn32 := ref8 v0 p1015
      rw [op_free hn29 hn30 hn31 hn32]
      by_cases hm33 : c1 v1 (node (node v0 v0) (node p1015 p1015))
      · obtain ⟨p1020, p1021, p1022, ea34, eb35⟩ := c1_elim hm33
        have e36 := (ea34).symm
        subst e36
        have e37 := eb35
        subst e37
        rw [op_c1 (node (node v0 v0) (node p1015 p1015)) p1021 p1022]
        have hn38 := ref9 p1021 v0 p1015 p1022
        have hn39 := ref10 p1021 v0 p1015 p1022
        have hn40 := ref11 p1021 v0 p1015 p1022
        have hn41 := ref12 p1021 v0 p1015 p1022
        rw [op_free hn38 hn39 hn40 hn41]
        have hn42 := ref13 p1021 v0 p1015 p1022
        have hn43 := ref14 p1021 v0 p1015 p1022
        rw [op_c3 p1021 v0 (node p1015 p1015) p1022 hn42 hn43]
      by_cases hm44 : c2 v1 (node (node v0 v0) (node p1015 p1015))
      · obtain ⟨p1023, p1024, p1025, p1026, ea45, eb46⟩ := c2_elim hm44
        have e47 := (ea45).symm
        subst e47
        have e48 := Tr.node.inj eb46
        have e49 := e48.1
        subst e49
        have e50 := Tr.node.inj e48.2
        have e51 := (e50.1).symm
        subst e51
        have e52 := Tr.node.inj e50.2
        have e53 := (e52.1).symm
        subst e53
        have e54 := Tr.node.inj e52.2
        have e55 := (e54.1).symm
        subst e55
        have e56 := e54.2
        subst e56
        rw [op_c2 (node (node v0 v0) (node v0 v0)) (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) hm33]
        have hn57 := ref15 v0
        have hn58 := ref16 v0
        have hn59 := ref17 v0
        have hn60 := ref18 v0
        rw [op_free hn57 hn58 hn59 hn60]
        have hn61 := ref19 v0
        rw [op_c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) v0 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) hn61]
      by_cases hm62 : c3 v1 (node (node v0 v0) (node p1015 p1015))
      · obtain ⟨p1027, p1028, p1029, p1030, ea63, eb64⟩ := c3_elim hm62
        have e65 := (ea63).symm
        subst e65
        have e66 := Tr.node.inj eb64
        have e67 := Tr.node.inj e66.1
        have e68 := (e67.1).symm
        subst e68
        have e69 := Tr.node.inj e67.2
        have e70 := Tr.node.inj e69.1
        have e71 := (e70.1).symm
        subst e71
        have e72 := e69.2
        subst e72
        have e73 := Tr.node.inj e66.2
        have e74 := (e73.1).symm
        subst e74
        have e75 := e73.2
        subst e75
        rw [op_c3 p1027 p1027 (node p1027 p1027) (node p1027 p1027) hm33 hm44]
        have hn76 := ref20 p1027
        have hn77 := ref21 p1027
        have hn78 := ref22 p1027
        have hn79 := ref23 p1027
        rw [op_free hn76 hn77 hn78 hn79]
        have hn80 := ref24 p1027
        have hn81 := ref25 p1027
        have hn82 := ref26 p1027
        rw [op_c4 p1027 (node p1027 p1027) hn80 hn81 hn82]
      have hn83 := ref27 v1 v0 p1015
      rw [op_free hm33 hm44 hm62 hn83]
      have hn84 := ref28 v1 v0 p1015
      have hn85 := ref29 v1 v0 p1015
      have hn86 := ref30 v1 v0 p1015
      have hn87 := ref31 v1 v0 p1015
      rw [op_free hn84 hn85 hn86 hn87]
      rw [op_c1 v1 v0 (node p1015 p1015)]
    have hn88 := ref32 v3 p1015 p1016 v0
    have hn89 := ref33 v3 p1015 p1016 v0
    have hn90 := ref34 v3 p1015 p1016 v0
    rw [op_free hm18 hn88 hn89 hn90]
    have hn91 := ref35 p1015 v3 p1016 v0
    have hn92 := ref36 p1015 v3 p1016 v0
    have hn93 := ref37 p1015 v3 p1016 v0
    have hn94 := ref38 p1015 v3 p1016 v0
    rw [op_free hn91 hn92 hn93 hn94]
    have hn95 := ref39 v0 p1015 v3 p1016
    have hn96 := ref40 v0 p1015 v3 p1016
    have hn97 := ref41 v0 p1015 v3 p1016
    have hn98 := ref42 v0 p1015 v3 p1016
    rw [op_free hn95 hn96 hn97 hn98]
    by_cases hm99 : c1 v1 (node (node v0 v0) (node p1015 (node (node (node v3 (node (node p1015 p1015) p1016)) v3) v0)))
    · obtain ⟨p1031, p1032, p1033, ea100, eb101⟩ := c1_elim hm99
      have e102 := (ea100).symm
      subst e102
      have e103 := eb101
      subst e103
      rw [op_c1 (node (node v0 v0) (node p1015 (node (node (node v3 (node (node p1015 p1015) p1016)) v3) v0))) p1032 p1033]
      have hn104 := ref43 p1032 v0 p1015 v3 p1016 p1033
      have hn105 := ref44 p1032 v0 p1015 v3 p1016 p1033
      have hn106 := ref45 p1032 v0 p1015 v3 p1016 p1033
      have hn107 := ref46 p1032 v0 p1015 v3 p1016 p1033
      rw [op_free hn104 hn105 hn106 hn107]
      have hn108 := ref47 p1032 v0 p1015 v3 p1016 p1033
      have hn109 := ref48 p1032 v0 p1015 v3 p1016 p1033
      rw [op_c3 p1032 v0 (node p1015 (node (node (node v3 (node (node p1015 p1015) p1016)) v3) v0)) p1033 hn108 hn109]
    have hn110 := ref49 v1 v0 p1015 v3 p1016
    have hn111 := ref50 v1 v0 p1015 v3 p1016
    have hn112 := ref51 v1 v0 p1015 v3 p1016
    rw [op_free hm99 hn110 hn111 hn112]
    have hn113 := ref52 v1 v0 p1015 v3 p1016
    have hn114 := ref53 v1 v0 p1015 v3 p1016
    have hn115 := ref54 v1 v0 p1015 v3 p1016
    have hn116 := ref55 v1 v0 p1015 v3 p1016
    rw [op_free hn113 hn114 hn115 hn116]
    rw [op_c1 v1 v0 (node p1015 (node (node (node v3 (node (node p1015 p1015) p1016)) v3) v0))]
  by_cases hm117 : c2 v2 v3
  · obtain ⟨p1034, p1035, p1036, p1037, ea118, eb119⟩ := c2_elim hm117
    have e120 := (ea118).symm
    subst e120
    have e121 := (eb119).symm
    subst e121
    rw [op_c2 p1034 p1035 p1036 p1037 hm13]
    have hn122 := ref56 p1034 p1035 p1036 p1037 v0
    by_cases hm123 : c2 (node p1034 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) v0
    · obtain ⟨p1038, p1039, p1040, p1041, ea124, eb125⟩ := c2_elim hm123
      have e126 := Tr.node.inj ea124
      have e127 := e126.1
      subst e127
      have e128 := Tr.node.inj e126.2
      have e129 := e128.1
      subst e129
      have e130 := Tr.node.inj e128.2
      have e131 := Tr.node.inj e130.1
      have e132 := e131.1
      subst e132
      have e133 := Tr.node.inj e130.2
      have e134 := Tr.node.inj e133.2
      have e135 := e134.2
      subst e135
      have e136 := (eb125).symm
      subst e136
      rw [op_c2 p1034 p1035 p1036 p1037 hn122]
      rw [op_free (nf_c1 (nf_l (nf_r hv0))) (nf_c2 (nf_l (nf_r hv0))) (nf_c3 (nf_l (nf_r hv0))) (nf_c4 (nf_l (nf_r hv0)))]
      have hn137 := ref57 p1035 p1036 p1034 p1037
      have hn138 := ref58 p1035 p1036 p1034 p1037
      have hn139 := ref59 p1035 p1036 p1034 p1037
      have hn140 := ref60 p1035 p1036 p1034 p1037
      rw [op_free hn137 hn138 hn139 hn140]
      by_cases hm141 : c1 v1 (node (node (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037)))) (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) (node p1036 p1036))
      · obtain ⟨p1042, p1043, p1044, ea142, eb143⟩ := c1_elim hm141
        have e144 := (ea142).symm
        subst e144
        have e145 := eb143
        subst e145
        rw [op_c1 (node (node (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037)))) (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) (node p1036 p1036)) p1043 p1044]
        have hn146 := ref61 p1043 p1035 p1036 p1034 p1037 p1044
        have hn147 := ref62 p1043 p1035 p1036 p1034 p1037 p1044
        have hn148 := ref63 p1043 p1035 p1036 p1034 p1037 p1044
        have hn149 := ref64 p1043 p1035 p1036 p1034 p1037 p1044
        rw [op_free hn146 hn147 hn148 hn149]
        have hn150 := ref65 p1043 p1035 p1036 p1034 p1037 p1044
        have hn151 := ref66 p1043 p1035 p1036 p1034 p1037 p1044
        rw [op_c3 p1043 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037)))) (node p1036 p1036) p1044 hn150 hn151]
      have hn152 := ref67 v1 p1035 p1036 p1034 p1037
      have hn153 := ref68 v1 p1035 p1036 p1034 p1037
      have hn154 := ref69 v1 p1035 p1036 p1034 p1037
      rw [op_free hm141 hn152 hn153 hn154]
      have hn155 := ref70 v1 p1035 p1036 p1034 p1037
      have hn156 := ref71 v1 p1035 p1036 p1034 p1037
      have hn157 := ref72 v1 p1035 p1036 p1034 p1037
      have hn158 := ref73 v1 p1035 p1036 p1034 p1037
      rw [op_free hn155 hn156 hn157 hn158]
      rw [op_c1 v1 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037)))) (node p1036 p1036)]
    have hn159 := ref74 p1034 p1035 p1036 p1037 v0
    have hn160 := ref75 p1034 p1035 p1036 p1037 v0 hm123
    rw [op_free hn122 hm123 hn159 hn160]
    have hn161 := ref76 p1036 p1034 p1035 p1037 v0
    have hn162 := ref77 p1036 p1034 p1035 p1037 v0
    have hn163 := ref78 p1036 p1034 p1035 p1037 v0
    have hn164 := ref79 p1036 p1034 p1035 p1037 v0
    rw [op_free hn161 hn162 hn163 hn164]
    have hn165 := ref80 v0 p1036 p1034 p1035 p1037
    have hn166 := ref81 v0 p1036 p1034 p1035 p1037
    have hn167 := ref82 v0 p1036 p1034 p1035 p1037
    have hn168 := ref83 v0 p1036 p1034 p1035 p1037
    rw [op_free hn165 hn166 hn167 hn168]
    by_cases hm169 : c1 v1 (node (node v0 v0) (node p1036 (node (node p1034 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) v0)))
    · obtain ⟨p1045, p1046, p1047, ea170, eb171⟩ := c1_elim hm169
      have e172 := (ea170).symm
      subst e172
      have e173 := eb171
      subst e173
      rw [op_c1 (node (node v0 v0) (node p1036 (node (node p1034 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) v0))) p1046 p1047]
      have hn174 := ref84 p1046 v0 p1036 p1034 p1035 p1037 p1047
      have hn175 := ref85 p1046 v0 p1036 p1034 p1035 p1037 p1047
      have hn176 := ref86 p1046 v0 p1036 p1034 p1035 p1037 p1047
      have hn177 := ref87 p1046 v0 p1036 p1034 p1035 p1037 p1047
      rw [op_free hn174 hn175 hn176 hn177]
      have hn178 := ref88 p1046 v0 p1036 p1034 p1035 p1037 p1047
      have hn179 := ref89 p1046 v0 p1036 p1034 p1035 p1037 p1047
      rw [op_c3 p1046 v0 (node p1036 (node (node p1034 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) v0)) p1047 hn178 hn179]
    have hn180 := ref90 v1 v0 p1036 p1034 p1035 p1037
    have hn181 := ref91 v1 v0 p1036 p1034 p1035 p1037
    have hn182 := ref92 v1 v0 p1036 p1034 p1035 p1037
    rw [op_free hm169 hn180 hn181 hn182]
    have hn183 := ref93 v1 v0 p1036 p1034 p1035 p1037
    have hn184 := ref94 v1 v0 p1036 p1034 p1035 p1037
    have hn185 := ref95 v1 v0 p1036 p1034 p1035 p1037
    have hn186 := ref96 v1 v0 p1036 p1034 p1035 p1037
    rw [op_free hn183 hn184 hn185 hn186]
    rw [op_c1 v1 v0 (node p1036 (node (node p1034 (node p1035 (node (node p1036 p1036) (node (node p1034 p1034) (node (node p1035 p1035) p1037))))) v0))]
  by_cases hm187 : c3 v2 v3
  · obtain ⟨p1048, p1049, p1050, p1051, ea188, eb189⟩ := c3_elim hm187
    have e190 := (ea188).symm
    subst e190
    have e191 := (eb189).symm
    subst e191
    rw [op_c3 p1048 p1049 p1050 p1051 hm13 hm117]
    have hn192 := ref97 p1048 p1049 p1050 p1051 v0
    have hn193 := ref98 p1048 p1049 p1050 p1051 v0
    by_cases hm194 : c3 (node p1048 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) v0
    · obtain ⟨p1052, p1053, p1054, p1055, ea195, eb196⟩ := c3_elim hm194
      have e197 := Tr.node.inj ea195
      have e198 := e197.1
      subst e198
      have e199 := Tr.node.inj e197.2
      have e200 := Tr.node.inj e199.1
      have e201 := Tr.node.inj e200.1
      have e202 := Tr.node.inj e201.1
      have e203 := e202.1
      subst e203
      have e204 := e201.2
      subst e204
      have e205 := Tr.node.inj e200.2
      have e206 := e205.2
      subst e206
      have e207 := (eb196).symm
      subst e207
      rw [op_c3 p1048 p1049 p1050 p1051 hn192 hn193]
      rw [op_free (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0))))]
      have hn208 := ref99 p1049 p1050 p1048 p1051
      have hn209 := ref100 p1049 p1050 p1048 p1051
      have hn210 := ref101 p1049 p1050 p1048 p1051
      have hn211 := ref102 p1049 p1050 p1048 p1051
      rw [op_free hn208 hn209 hn210 hn211]
      by_cases hm212 : c1 v1 (node (node (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050)) (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) (node p1049 p1049))
      · obtain ⟨p1056, p1057, p1058, ea213, eb214⟩ := c1_elim hm212
        have e215 := (ea213).symm
        subst e215
        have e216 := eb214
        subst e216
        rw [op_c1 (node (node (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050)) (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) (node p1049 p1049)) p1057 p1058]
        have hn217 := ref103 p1057 p1049 p1050 p1048 p1051 p1058
        have hn218 := ref104 p1057 p1049 p1050 p1048 p1051 p1058
        have hn219 := ref105 p1057 p1049 p1050 p1048 p1051 p1058
        have hn220 := ref106 p1057 p1049 p1050 p1048 p1051 p1058
        rw [op_free hn217 hn218 hn219 hn220]
        have hn221 := ref107 p1057 p1049 p1050 p1048 p1051 p1058
        have hn222 := ref108 p1057 p1049 p1050 p1048 p1051 p1058
        rw [op_c3 p1057 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050)) (node p1049 p1049) p1058 hn221 hn222]
      have hn223 := ref109 v1 p1049 p1050 p1048 p1051
      have hn224 := ref110 v1 p1049 p1050 p1048 p1051
      have hn225 := ref111 v1 p1049 p1050 p1048 p1051
      rw [op_free hm212 hn223 hn224 hn225]
      have hn226 := ref112 v1 p1049 p1050 p1048 p1051
      have hn227 := ref113 v1 p1049 p1050 p1048 p1051
      have hn228 := ref114 v1 p1049 p1050 p1048 p1051
      have hn229 := ref115 v1 p1049 p1050 p1048 p1051
      rw [op_free hn226 hn227 hn228 hn229]
      rw [op_c1 v1 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050)) (node p1049 p1049)]
    have hn230 := ref116 p1048 p1049 p1050 p1051 v0
    rw [op_free hn192 hn193 hm194 hn230]
    have hn231 := ref117 p1049 p1048 p1050 p1051 v0
    have hn232 := ref118 p1049 p1048 p1050 p1051 v0
    have hn233 := ref119 p1049 p1048 p1050 p1051 v0
    have hn234 := ref120 p1049 p1048 p1050 p1051 v0
    rw [op_free hn231 hn232 hn233 hn234]
    have hn235 := ref121 v0 p1049 p1048 p1050 p1051
    have hn236 := ref122 v0 p1049 p1048 p1050 p1051
    have hn237 := ref123 v0 p1049 p1048 p1050 p1051
    have hn238 := ref124 v0 p1049 p1048 p1050 p1051
    rw [op_free hn235 hn236 hn237 hn238]
    by_cases hm239 : c1 v1 (node (node v0 v0) (node p1049 (node (node p1048 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) v0)))
    · obtain ⟨p1059, p1060, p1061, ea240, eb241⟩ := c1_elim hm239
      have e242 := (ea240).symm
      subst e242
      have e243 := eb241
      subst e243
      rw [op_c1 (node (node v0 v0) (node p1049 (node (node p1048 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) v0))) p1060 p1061]
      have hn244 := ref125 p1060 v0 p1049 p1048 p1050 p1051 p1061
      have hn245 := ref126 p1060 v0 p1049 p1048 p1050 p1051 p1061
      have hn246 := ref127 p1060 v0 p1049 p1048 p1050 p1051 p1061
      have hn247 := ref128 p1060 v0 p1049 p1048 p1050 p1051 p1061
      rw [op_free hn244 hn245 hn246 hn247]
      have hn248 := ref129 p1060 v0 p1049 p1048 p1050 p1051 p1061
      have hn249 := ref130 p1060 v0 p1049 p1048 p1050 p1051 p1061
      rw [op_c3 p1060 v0 (node p1049 (node (node p1048 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) v0)) p1061 hn248 hn249]
    have hn250 := ref131 v1 v0 p1049 p1048 p1050 p1051
    have hn251 := ref132 v1 v0 p1049 p1048 p1050 p1051
    have hn252 := ref133 v1 v0 p1049 p1048 p1050 p1051
    rw [op_free hm239 hn250 hn251 hn252]
    have hn253 := ref134 v1 v0 p1049 p1048 p1050 p1051
    have hn254 := ref135 v1 v0 p1049 p1048 p1050 p1051
    have hn255 := ref136 v1 v0 p1049 p1048 p1050 p1051
    have hn256 := ref137 v1 v0 p1049 p1048 p1050 p1051
    rw [op_free hn253 hn254 hn255 hn256]
    rw [op_c1 v1 v0 (node p1049 (node (node p1048 (node (node (node (node p1049 p1049) p1050) (node (node p1048 p1048) p1051)) (node (node p1049 p1049) p1050))) v0))]
  by_cases hm257 : c4 v2 v3
  · obtain ⟨p1062, p1063, ea258, eb259⟩ := c4_elim hm257
    have e260 := (ea258).symm
    subst e260
    have e261 := (eb259).symm
    subst e261
    rw [op_c4 p1062 p1063 hm13 hm117 hm187]
    have hn262 := ref138 p1062 p1063 v0
    have hn263 := ref139 p1062 p1063 v0 hm117
    have hn264 := ref140 p1062 p1063 v0
    by_cases hm265 : c4 (node p1062 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) v0
    · obtain ⟨p1064, p1065, ea266, eb267⟩ := c4_elim hm265
      have e268 := Tr.node.inj ea266
      have e269 := e268.1
      subst e269
      have e270 := Tr.node.inj e268.2
      have e271 := Tr.node.inj e270.2
      have e272 := Tr.node.inj e271.1
      have e273 := Tr.node.inj e272.1
      have e274 := e273.2
      subst e274
      have e275 := (eb267).symm
      subst e275
      rw [op_c4 p1062 p1063 hn262 hn263 hn264]
      rw [op_free (nf_c1 (nf_l (nf_r hv0))) (nf_c2 (nf_l (nf_r hv0))) (nf_c3 (nf_l (nf_r hv0))) (nf_c4 (nf_l (nf_r hv0)))]
      have hn276 := ref141 p1062 p1063
      have hn277 := ref142 p1062 p1063
      have hn278 := ref143 p1062 p1063
      have hn279 := ref144 p1062 p1063
      rw [op_free hn276 hn277 hn278 hn279]
      by_cases hm280 : c1 v1 (node (node (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063))) (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)))
      · obtain ⟨p1066, p1067, p1068, ea281, eb282⟩ := c1_elim hm280
        have e283 := (ea281).symm
        subst e283
        have e284 := eb282
        subst e284
        rw [op_c1 (node (node (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063))) (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063))) p1067 p1068]
        have hn285 := ref145 p1067 p1062 p1063 p1068
        have hn286 := ref146 p1067 p1062 p1063 p1068
        have hn287 := ref147 p1067 p1062 p1063 p1068
        have hn288 := ref148 p1067 p1062 p1063 p1068
        rw [op_free hn285 hn286 hn287 hn288]
        have hn289 := ref149 p1067 p1062 p1063 p1068
        have hn290 := ref150 p1067 p1062 p1063 p1068
        rw [op_c3 p1067 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063))) (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) p1068 hn289 hn290]
      have hn291 := ref151 v1 p1062 p1063
      have hn292 := ref152 v1 p1062 p1063
      have hn293 := ref153 v1 p1062 p1063
      rw [op_free hm280 hn291 hn292 hn293]
      have hn294 := ref154 v1 p1062 p1063
      have hn295 := ref155 v1 p1062 p1063
      have hn296 := ref156 v1 p1062 p1063
      have hn297 := ref157 v1 p1062 p1063
      rw [op_free hn294 hn295 hn296 hn297]
      rw [op_c1 v1 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063))) (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063))]
    rw [op_free hn262 hn263 hn264 hm265]
    have hn298 := ref158 p1062 p1063 v0
    have hn299 := ref159 p1062 p1063 v0
    have hn300 := ref160 p1062 p1063 v0
    have hn301 := ref161 p1062 p1063 v0
    rw [op_free hn298 hn299 hn300 hn301]
    have hn302 := ref162 v0 p1062 p1063
    have hn303 := ref163 v0 p1062 p1063
    have hn304 := ref164 v0 p1062 p1063
    have hn305 := ref165 v0 p1062 p1063
    rw [op_free hn302 hn303 hn304 hn305]
    by_cases hm306 : c1 v1 (node (node v0 v0) (node (node (node p1062 p1062) p1063) (node (node p1062 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) v0)))
    · obtain ⟨p1069, p1070, p1071, ea307, eb308⟩ := c1_elim hm306
      have e309 := (ea307).symm
      subst e309
      have e310 := eb308
      subst e310
      rw [op_c1 (node (node v0 v0) (node (node (node p1062 p1062) p1063) (node (node p1062 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) v0))) p1070 p1071]
      have hn311 := ref166 p1070 v0 p1062 p1063 p1071
      have hn312 := ref167 p1070 v0 p1062 p1063 p1071
      have hn313 := ref168 p1070 v0 p1062 p1063 p1071
      have hn314 := ref169 p1070 v0 p1062 p1063 p1071
      rw [op_free hn311 hn312 hn313 hn314]
      have hn315 := ref170 p1070 v0 p1062 p1063 p1071
      have hn316 := ref171 p1070 v0 p1062 p1063 p1071
      rw [op_c3 p1070 v0 (node (node (node p1062 p1062) p1063) (node (node p1062 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) v0)) p1071 hn315 hn316]
    have hn317 := ref172 v1 v0 p1062 p1063
    have hn318 := ref173 v1 v0 p1062 p1063
    have hn319 := ref174 v1 v0 p1062 p1063
    rw [op_free hm306 hn317 hn318 hn319]
    have hn320 := ref175 v1 v0 p1062 p1063
    have hn321 := ref176 v1 v0 p1062 p1063
    have hn322 := ref177 v1 v0 p1062 p1063
    have hn323 := ref178 v1 v0 p1062 p1063
    rw [op_free hn320 hn321 hn322 hn323]
    rw [op_c1 v1 v0 (node (node (node p1062 p1062) p1063) (node (node p1062 (node p1062 (node (node (node (node p1062 p1062) p1063) (node (node p1062 p1062) p1063)) (node (node p1062 p1062) p1063)))) v0))]
  rw [op_free hm13 hm117 hm187 hm257]
  by_cases hm324 : c1 v2 v0
  · obtain ⟨p1072, p1073, p1074, ea325, eb326⟩ := c1_elim hm324
    have e327 := (ea325).symm
    subst e327
    have e328 := eb326
    subst e328
    rw [op_c1 v0 p1073 p1074]
    have hn329 := ref179 v0 p1073 p1074 v3
    have hn330 := ref180 v0 p1073 p1074 v3
    have hn331 := ref181 v0 p1073 p1074 v3
    have hn332 := ref182 v0 p1073 p1074 v3
    rw [op_free hn329 hn330 hn331 hn332]
    have hn333 := ref183 v0 p1073 p1074 v3
    have hn334 := ref184 v0 p1073 p1074 v3
    have hn335 := ref185 v0 p1073 p1074 v3
    have hn336 := ref186 v0 p1073 p1074 v3
    rw [op_free hn333 hn334 hn335 hn336]
    by_cases hm337 : c1 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p1073 p1073) p1074)) v0) v3) p1073))
    · obtain ⟨p1075, p1076, p1077, ea338, eb339⟩ := c1_elim hm337
      have e340 := (ea338).symm
      subst e340
      have e341 := eb339
      subst e341
      rw [op_c1 (node (node v0 v0) (node (node (node (node v0 (node (node p1073 p1073) p1074)) v0) v3) p1073)) p1076 p1077]
      have hn342 := ref187 p1076 v0 p1073 p1074 v3 p1077
      have hn343 := ref188 p1076 v0 p1073 p1074 v3 p1077
      have hn344 := ref189 p1076 v0 p1073 p1074 v3 p1077
      have hn345 := ref190 p1076 v0 p1073 p1074 v3 p1077
      rw [op_free hn342 hn343 hn344 hn345]
      have hn346 := ref191 p1076 v0 p1073 p1074 v3 p1077
      have hn347 := ref192 p1076 v0 p1073 p1074 v3 p1077
      rw [op_c3 p1076 v0 (node (node (node (node v0 (node (node p1073 p1073) p1074)) v0) v3) p1073) p1077 hn346 hn347]
    by_cases hm348 : c2 v1 (node (node v0 v0) (node (node (node (node v0 (node (node p1073 p1073) p1074)) v0) v3) p1073))
    · obtain ⟨p1078, p1079, p1080, p1081, ea349, eb350⟩ := c2_elim hm348
      have e351 := (ea349).symm
      subst e351
      have e352 := Tr.node.inj eb350
      have e353 := e352.1
      subst e353
      have e354 := Tr.node.inj e352.2
      have e355 := Tr.node.inj e354.1
      have e356 := e355.1
      subst e356
      have e357 := (e355.2).symm
      subst e357
      have e358 := (e354.2).symm
      subst e358
      rw [op_c2 p1078 (node v0 v0) (node (node v0 (node (node (node (node p1078 p1078) (node (node (node v0 v0) (node v0 v0)) p1081)) (node (node p1078 p1078) (node (node (node v0 v0) (node v0 v0)) p1081))) p1074)) v0) p1081 hm337]
      have hn359 := ref193 v0 p1078 p1081 p1074
      have hn360 := ref194 v0 p1078 p1081 p1074
      have hn361 := ref195 v0 p1078 p1081 p1074
      have hn362 := ref196 v0 p1078 p1081 p1074
      rw [op_free hn359 hn360 hn361 hn362]
      have hn363 := ref197 v0 p1078 p1081 p1074
      rw [op_c2 (node (node v0 (node (node (node (node p1078 p1078) (node (node (node v0 v0) (node v0 v0)) p1081)) (node (node p1078 p1078) (node (node (node v0 v0) (node v0 v0)) p1081))) p1074)) v0) p1078 v0 (node (node (node v0 v0) (node v0 v0)) p1081) hn363]
    have hn364 := ref198 v1 v0 p1073 p1074 v3
    have hn365 := ref199 v1 v0 p1073 p1074 v3
    rw [op_free hm337 hm348 hn364 hn365]
    have hn366 := ref200 v1 v0 p1073 p1074 v3
    have hn367 := ref201 v1 v0 p1073 p1074 v3
    have hn368 := ref202 v1 v0 p1073 p1074 v3
    have hn369 := ref203 v1 v0 p1073 p1074 v3
    rw [op_free hn366 hn367 hn368 hn369]
    rw [op_c1 v1 v0 (node (node (node (node v0 (node (node p1073 p1073) p1074)) v0) v3) p1073)]
  by_cases hm370 : c2 v2 v0
  · obtain ⟨p1082, p1083, p1084, p1085, ea371, eb372⟩ := c2_elim hm370
    have e373 := (ea371).symm
    subst e373
    have e374 := (eb372).symm
    subst e374
    rw [op_c2 p1082 p1083 p1084 p1085 hm324]
    by_cases hm375 : c1 (node (node p1082 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) v3) p1084
    · obtain ⟨p1086, p1087, p1088, ea376, eb377⟩ := c1_elim hm375
      have e378 := Tr.node.inj ea376
      have e379 := Tr.node.inj e378.1
      have e380 := e379.1
      subst e380
      have e381 := Tr.node.inj e379.2
      have e382 := (e381.1).symm
      subst e382
      have e383 := e381.2
      subst e383
      have e384 := e378.2
      subst e384
      have e385 := (eb377).symm
      subst e385
      rw [op_c1 v3 p1087 (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085)))]
      have hn386 := ref204 p1087 v3 p1085
      have hn387 := ref205 p1087 v3 p1085
      have hn388 := ref206 p1087 v3 p1085
      have hn389 := ref207 p1087 v3 p1085
      rw [op_free hn386 hn387 hn388 hn389]
      by_cases hm390 : c1 v1 (node (node (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085)))) (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085))))) p1087)
      · obtain ⟨p1089, p1090, p1091, ea391, eb392⟩ := c1_elim hm390
        have e393 := (ea391).symm
        subst e393
        have e394 := eb392
        subst e394
        rw [op_c1 (node (node (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085)))) (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085))))) p1087) p1090 p1091]
        have hn395 := ref208 p1090 p1087 v3 p1085 p1091
        have hn396 := ref209 p1090 p1087 v3 p1085 p1091
        have hn397 := ref210 p1090 p1087 v3 p1085 p1091
        have hn398 := ref211 p1090 p1087 v3 p1085 p1091
        rw [op_free hn395 hn396 hn397 hn398]
        have hn399 := ref212 p1090 p1087 v3 p1085 p1091
        have hn400 := ref213 p1090 p1087 v3 p1085 p1091
        rw [op_c3 p1090 (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085)))) p1087 p1091 hn399 hn400]
      have hn401 := ref214 v1 p1087 v3 p1085
      have hn402 := ref215 v1 p1087 v3 p1085
      have hn403 := ref216 v1 p1087 v3 p1085
      rw [op_free hm390 hn401 hn402 hn403]
      have hn404 := ref217 v1 p1087 v3 p1085
      have hn405 := ref218 v1 p1087 v3 p1085
      have hn406 := ref219 v1 p1087 v3 p1085
      have hn407 := ref220 v1 p1087 v3 p1085
      rw [op_free hn404 hn405 hn406 hn407]
      rw [op_c1 v1 (node (node p1087 p1087) (node (node v3 v3) (node (node v3 v3) (node (node (node p1087 p1087) (node p1087 p1087)) p1085)))) p1087]
    have hn408 := ref221 p1082 p1083 p1084 p1085 v3
    have hn409 := ref222 p1082 p1083 p1084 p1085 v3
    have hn410 := ref223 p1082 p1083 p1084 p1085 v3
    rw [op_free hm375 hn408 hn409 hn410]
    have hn411 := ref224 p1083 p1084 p1082 p1085 v3
    have hn412 := ref225 p1083 p1084 p1082 p1085 v3
    have hn413 := ref226 p1083 p1084 p1082 p1085 v3
    have hn414 := ref227 p1083 p1084 p1082 p1085 v3
    rw [op_free hn411 hn412 hn413 hn414]
    by_cases hm415 : c1 v1 (node (node (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085)))) (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) (node (node (node p1082 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) v3) p1084))
    · obtain ⟨p1092, p1093, p1094, ea416, eb417⟩ := c1_elim hm415
      have e418 := (ea416).symm
      subst e418
      have e419 := eb417
      subst e419
      rw [op_c1 (node (node (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085)))) (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) (node (node (node p1082 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) v3) p1084)) p1093 p1094]
      have hn420 := ref228 p1093 p1083 p1084 p1082 p1085 v3 p1094
      have hn421 := ref229 p1093 p1083 p1084 p1082 p1085 v3 p1094
      have hn422 := ref230 p1093 p1083 p1084 p1082 p1085 v3 p1094
      have hn423 := ref231 p1093 p1083 p1084 p1082 p1085 v3 p1094
      rw [op_free hn420 hn421 hn422 hn423]
      have hn424 := ref232 p1093 p1083 p1084 p1082 p1085 v3 p1094
      have hn425 := ref233 p1093 p1083 p1084 p1082 p1085 v3 p1094
      rw [op_c3 p1093 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085)))) (node (node (node p1082 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) v3) p1084) p1094 hn424 hn425]
    have hn426 := ref234 v1 p1083 p1084 p1082 p1085 v3
    have hn427 := ref235 v1 p1083 p1084 p1082 p1085 v3
    have hn428 := ref236 v1 p1083 p1084 p1082 p1085 v3
    rw [op_free hm415 hn426 hn427 hn428]
    have hn429 := ref237 v1 p1083 p1084 p1082 p1085 v3
    have hn430 := ref238 v1 p1083 p1084 p1082 p1085 v3
    have hn431 := ref239 v1 p1083 p1084 p1082 p1085 v3
    have hn432 := ref240 v1 p1083 p1084 p1082 p1085 v3
    rw [op_free hn429 hn430 hn431 hn432]
    rw [op_c1 v1 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085)))) (node (node (node p1082 (node p1083 (node (node p1084 p1084) (node (node p1082 p1082) (node (node p1083 p1083) p1085))))) v3) p1084)]
  by_cases hm433 : c3 v2 v0
  · obtain ⟨p1095, p1096, p1097, p1098, ea434, eb435⟩ := c3_elim hm433
    have e436 := (ea434).symm
    subst e436
    have e437 := (eb435).symm
    subst e437
    rw [op_c3 p1095 p1096 p1097 p1098 hm324 hm370]
    by_cases hm438 : c1 (node (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) v3) p1096
    · obtain ⟨p1099, p1100, p1101, ea439, eb440⟩ := c1_elim hm438
      have e441 := Tr.node.inj ea439
      have e442 := Tr.node.inj e441.1
      have e443 := e442.1
      subst e443
      have e444 := Tr.node.inj e442.2
      have e445 := Tr.node.inj e444.1
      have e446 := e445.1
      subst e446
      have e447 := Tr.node.inj e445.2
      have e448 := Tr.node.inj e447.1
      have e449 := e448.1
      subst e449
      have e450 := (e447.2).symm
      subst e450
      have e451 := e444.2
      subst e451
      have e452 := e441.2
      subst e452
      rw [op_c1 v3 (node (node v3 v3) p1097) (node (node v3 v3) p1097)]
      have hn453 := ref241 v3 p1097
      have hn454 := ref242 v3 p1097
      have hn455 := ref243 v3 p1097
      have hn456 := ref244 v3 p1097
      rw [op_free hn453 hn454 hn455 hn456]
      by_cases hm457 : c1 v1 (node (node (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097)) (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097))) (node (node v3 v3) p1097))
      · obtain ⟨p1102, p1103, p1104, ea458, eb459⟩ := c1_elim hm457
        have e460 := (ea458).symm
        subst e460
        have e461 := eb459
        subst e461
        rw [op_c1 (node (node (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097)) (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097))) (node (node v3 v3) p1097)) p1103 p1104]
        have hn462 := ref245 p1103 v3 p1097 p1104
        have hn463 := ref246 p1103 v3 p1097 p1104
        have hn464 := ref247 p1103 v3 p1097 p1104
        have hn465 := ref248 p1103 v3 p1097 p1104
        rw [op_free hn462 hn463 hn464 hn465]
        have hn466 := ref249 p1103 v3 p1097 p1104
        have hn467 := ref250 p1103 v3 p1097 p1104
        rw [op_c3 p1103 (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097)) (node (node v3 v3) p1097) p1104 hn466 hn467]
      have hn468 := ref251 v1 v3 p1097
      have hn469 := ref252 v1 v3 p1097
      have hn470 := ref253 v1 v3 p1097
      rw [op_free hm457 hn468 hn469 hn470]
      have hn471 := ref254 v1 v3 p1097
      have hn472 := ref255 v1 v3 p1097
      have hn473 := ref256 v1 v3 p1097
      have hn474 := ref257 v1 v3 p1097
      rw [op_free hn471 hn472 hn473 hn474]
      rw [op_c1 v1 (node (node (node (node v3 v3) p1097) (node (node v3 v3) p1097)) (node (node v3 v3) p1097)) (node (node v3 v3) p1097)]
    have hn475 := ref258 p1095 p1096 p1097 p1098 v3
    have hn476 := ref259 p1095 p1096 p1097 p1098 v3
    have hn477 := ref260 p1095 p1096 p1097 p1098 v3
    rw [op_free hm438 hn475 hn476 hn477]
    have hn478 := ref261 p1096 p1097 p1095 p1098 v3
    have hn479 := ref262 p1096 p1097 p1095 p1098 v3
    have hn480 := ref263 p1096 p1097 p1095 p1098 v3
    have hn481 := ref264 p1096 p1097 p1095 p1098 v3
    rw [op_free hn478 hn479 hn480 hn481]
    by_cases hm482 : c1 v1 (node (node (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097)) (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) (node (node (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) v3) p1096))
    · obtain ⟨p1105, p1106, p1107, ea483, eb484⟩ := c1_elim hm482
      have e485 := (ea483).symm
      subst e485
      have e486 := eb484
      subst e486
      rw [op_c1 (node (node (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097)) (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) (node (node (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) v3) p1096)) p1106 p1107]
      have hn487 := ref265 p1106 p1096 p1097 p1095 p1098 v3 p1107
      have hn488 := ref266 p1106 p1096 p1097 p1095 p1098 v3 p1107
      have hn489 := ref267 p1106 p1096 p1097 p1095 p1098 v3 p1107
      have hn490 := ref268 p1106 p1096 p1097 p1095 p1098 v3 p1107
      rw [op_free hn487 hn488 hn489 hn490]
      have hn491 := ref269 p1106 p1096 p1097 p1095 p1098 v3 p1107
      have hn492 := ref270 p1106 p1096 p1097 p1095 p1098 v3 p1107
      rw [op_c3 p1106 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097)) (node (node (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) v3) p1096) p1107 hn491 hn492]
    have hn493 := ref271 v1 p1096 p1097 p1095 p1098 v3
    have hn494 := ref272 v1 p1096 p1097 p1095 p1098 v3
    have hn495 := ref273 v1 p1096 p1097 p1095 p1098 v3
    rw [op_free hm482 hn493 hn494 hn495]
    have hn496 := ref274 v1 p1096 p1097 p1095 p1098 v3
    have hn497 := ref275 v1 p1096 p1097 p1095 p1098 v3
    have hn498 := ref276 v1 p1096 p1097 p1095 p1098 v3
    have hn499 := ref277 v1 p1096 p1097 p1095 p1098 v3
    rw [op_free hn496 hn497 hn498 hn499]
    rw [op_c1 v1 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097)) (node (node (node p1095 (node (node (node (node p1096 p1096) p1097) (node (node p1095 p1095) p1098)) (node (node p1096 p1096) p1097))) v3) p1096)]
  by_cases hm500 : c4 v2 v0
  · obtain ⟨p1108, p1109, ea501, eb502⟩ := c4_elim hm500
    have e503 := (ea501).symm
    subst e503
    have e504 := (eb502).symm
    subst e504
    rw [op_c4 p1108 p1109 hm324 hm370 hm433]
    have hn505 := ref278 p1108 p1109 v3
    have hn506 := ref279 p1108 p1109 v3
    have hn507 := ref280 p1108 p1109 v3
    have hn508 := ref281 p1108 p1109 v3
    rw [op_free hn505 hn506 hn507 hn508]
    have hn509 := ref282 p1108 p1109 v3
    have hn510 := ref283 p1108 p1109 v3
    have hn511 := ref284 p1108 p1109 v3
    have hn512 := ref285 p1108 p1109 v3
    rw [op_free hn509 hn510 hn511 hn512]
    by_cases hm513 : c1 v1 (node (node (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109))) (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) (node (node (node p1108 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) v3) (node (node p1108 p1108) p1109)))
    · obtain ⟨p1110, p1111, p1112, ea514, eb515⟩ := c1_elim hm513
      have e516 := (ea514).symm
      subst e516
      have e517 := eb515
      subst e517
      rw [op_c1 (node (node (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109))) (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) (node (node (node p1108 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) v3) (node (node p1108 p1108) p1109))) p1111 p1112]
      have hn518 := ref286 p1111 p1108 p1109 v3 p1112
      have hn519 := ref287 p1111 p1108 p1109 v3 p1112
      have hn520 := ref288 p1111 p1108 p1109 v3 p1112
      have hn521 := ref289 p1111 p1108 p1109 v3 p1112
      rw [op_free hn518 hn519 hn520 hn521]
      have hn522 := ref290 p1111 p1108 p1109 v3 p1112
      have hn523 := ref291 p1111 p1108 p1109 v3 p1112
      rw [op_c3 p1111 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109))) (node (node (node p1108 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) v3) (node (node p1108 p1108) p1109)) p1112 hn522 hn523]
    have hn524 := ref292 v1 p1108 p1109 v3
    have hn525 := ref293 v1 p1108 p1109 v3
    have hn526 := ref294 v1 p1108 p1109 v3
    rw [op_free hm513 hn524 hn525 hn526]
    have hn527 := ref295 v1 p1108 p1109 v3
    have hn528 := ref296 v1 p1108 p1109 v3
    have hn529 := ref297 v1 p1108 p1109 v3
    have hn530 := ref298 v1 p1108 p1109 v3
    rw [op_free hn527 hn528 hn529 hn530]
    rw [op_c1 v1 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109))) (node (node (node p1108 (node p1108 (node (node (node (node p1108 p1108) p1109) (node (node p1108 p1108) p1109)) (node (node p1108 p1108) p1109)))) v3) (node (node p1108 p1108) p1109))]
  rw [op_free hm324 hm370 hm433 hm500]
  have hn531 := ref299 v2 v3 v0
  by_cases hm532 : c2 (node v2 v3) (node v2 v0)
  · obtain ⟨p1113, p1114, p1115, p1116, ea533, eb534⟩ := c2_elim hm532
    have e535 := Tr.node.inj ea533
    have e536 := e535.1
    subst e536
    have e537 := (e535.2).symm
    subst e537
    have e538 := Tr.node.inj eb534
    have e539 := e538.1
    subst e539
    have e540 := (e538.2).symm
    subst e540
    rw [op_c2 v2 v2 p1115 p1116 hn531]
    have hn541 := ref300 p1115 v2 p1116
    have hn542 := ref301 p1115 v2 p1116
    have hn543 := ref302 p1115 v2 p1116
    have hn544 := ref303 p1115 v2 p1116
    rw [op_free hn541 hn542 hn543 hn544]
    by_cases hm545 : c1 v1 (node (node (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116))) (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116)))) p1115)
    · obtain ⟨p1117, p1118, p1119, ea546, eb547⟩ := c1_elim hm545
      have e548 := (ea546).symm
      subst e548
      have e549 := eb547
      subst e549
      rw [op_c1 (node (node (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116))) (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116)))) p1115) p1118 p1119]
      have hn550 := ref304 p1118 p1115 v2 p1116 p1119
      have hn551 := ref305 p1118 p1115 v2 p1116 p1119
      have hn552 := ref306 p1118 p1115 v2 p1116 p1119
      have hn553 := ref307 p1118 p1115 v2 p1116 p1119
      rw [op_free hn550 hn551 hn552 hn553]
      have hn554 := ref308 p1118 p1115 v2 p1116 p1119
      have hn555 := ref309 p1118 p1115 v2 p1116 p1119
      rw [op_c3 p1118 (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116))) p1115 p1119 hn554 hn555]
    have hn556 := ref310 v1 p1115 v2 p1116
    have hn557 := ref311 v1 p1115 v2 p1116
    have hn558 := ref312 v1 p1115 v2 p1116
    rw [op_free hm545 hn556 hn557 hn558]
    have hn559 := ref313 v1 p1115 v2 p1116
    have hn560 := ref314 v1 p1115 v2 p1116
    have hn561 := ref315 v1 p1115 v2 p1116
    have hn562 := ref316 v1 p1115 v2 p1116
    rw [op_free hn559 hn560 hn561 hn562]
    rw [op_c1 v1 (node (node p1115 p1115) (node (node v2 v2) (node (node v2 v2) p1116))) p1115]
  have hn563 := ref317 v2 v3 v0
  by_cases hm564 : c4 (node v2 v3) (node v2 v0)
  · obtain ⟨p1120, p1121, ea565, eb566⟩ := c4_elim hm564
    have e567 := Tr.node.inj ea565
    have e568 := e567.1
    subst e568
    have e569 := (e567.2).symm
    subst e569
    have e570 := Tr.node.inj eb566
    have e571 := (e570.2).symm
    subst e571
    rw [op_c4 v2 p1121 hn531 hm532 hn563]
    have hn572 := ref241 v2 p1121
    have hn573 := ref242 v2 p1121
    have hn574 := ref243 v2 p1121
    have hn575 := ref244 v2 p1121
    rw [op_free hn572 hn573 hn574 hn575]
    by_cases hm576 : c1 v1 (node (node (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121)) (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121))) (node (node v2 v2) p1121))
    · obtain ⟨p1122, p1123, p1124, ea577, eb578⟩ := c1_elim hm576
      have e579 := (ea577).symm
      subst e579
      have e580 := eb578
      subst e580
      rw [op_c1 (node (node (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121)) (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121))) (node (node v2 v2) p1121)) p1123 p1124]
      have hn581 := ref245 p1123 v2 p1121 p1124
      have hn582 := ref246 p1123 v2 p1121 p1124
      have hn583 := ref247 p1123 v2 p1121 p1124
      have hn584 := ref248 p1123 v2 p1121 p1124
      rw [op_free hn581 hn582 hn583 hn584]
      have hn585 := ref249 p1123 v2 p1121 p1124
      have hn586 := ref250 p1123 v2 p1121 p1124
      rw [op_c3 p1123 (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121)) (node (node v2 v2) p1121) p1124 hn585 hn586]
    have hn587 := ref251 v1 v2 p1121
    have hn588 := ref252 v1 v2 p1121
    have hn589 := ref253 v1 v2 p1121
    rw [op_free hm576 hn587 hn588 hn589]
    have hn590 := ref254 v1 v2 p1121
    have hn591 := ref255 v1 v2 p1121
    have hn592 := ref256 v1 v2 p1121
    have hn593 := ref257 v1 v2 p1121
    rw [op_free hn590 hn591 hn592 hn593]
    rw [op_c1 v1 (node (node (node (node v2 v2) p1121) (node (node v2 v2) p1121)) (node (node v2 v2) p1121)) (node (node v2 v2) p1121)]
  rw [op_free hn531 hm532 hn563 hm564]
  have hn594 := ref318 v0 v2 v3
  have hn595 := ref319 v0 v2 v3
  have hn596 := ref320 v0 v2 v3
  have hn597 := ref321 v0 v2 v3
  rw [op_free hn594 hn595 hn596 hn597]
  by_cases hm598 : c1 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v0)))
  · obtain ⟨p1125, p1126, p1127, ea599, eb600⟩ := c1_elim hm598
    have e601 := (ea599).symm
    subst e601
    have e602 := eb600
    subst e602
    rw [op_c1 (node (node v0 v0) (node (node v2 v3) (node v2 v0))) p1126 p1127]
    have hn603 := ref322 p1126 v0 v2 v3 p1127
    have hn604 := ref323 p1126 v0 v2 v3 p1127
    have hn605 := ref324 p1126 v0 v2 v3 p1127
    have hn606 := ref325 p1126 v0 v2 v3 p1127
    rw [op_free hn603 hn604 hn605 hn606]
    have hn607 := ref326 p1126 v0 v2 v3 p1127
    have hn608 := ref327 p1126 v0 v2 v3 p1127
    rw [op_c3 p1126 v0 (node (node v2 v3) (node v2 v0)) p1127 hn607 hn608]
  have hn609 := ref328 v1 v0 v2 v3
  have hn610 := ref329 v1 v0 v2 v3
  have hn611 := ref330 v1 v0 v2 v3
  rw [op_free hm598 hn609 hn610 hn611]
  have hn612 := ref331 v1 v0 v2 v3
  have hn613 := ref332 v1 v0 v2 v3
  have hn614 := ref333 v1 v0 v2 v3
  have hn615 := ref334 v1 v0 v2 v3
  rw [op_free hn612 hn613 hn614 hn615]
  rw [op_c1 v1 v0 (node (node v2 v3) (node v2 v0))]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop (mop v2 v3) (mop v2 v0)))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*((z*w)*(z*x))))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f (f (f v1 (f (f v0 v0) (f (f v2 v3) (f v2 v0)))) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Af3e6644de5

#print axioms MDLab.TM10.Af3e6644de5.model
