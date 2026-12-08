/-!
# A term model for  x = (y*(x*z))*(x*(z*((z*z)*z)))  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A9677577a70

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

/-- rule 1:  (node X0 (node X1 X2)) * (node X1 (node X2 (node (node X2 X2) X2)))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (r (r a)))) ∧ b = (node (l (r a)) (node (r (r a)) (node (node (r (r a)) (r (r a))) (r (r a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node X1 X2)) ∧ b = (node X1 (node X2 (node (node X2 X2) X2))) :=
  ⟨(l a), (l (r a)), (r (r a)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node X1 X2)) (node X1 (node X2 (node (node X2 X2) X2))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X0 (node (node X1 (node (node X1 X1) X1)) (node (node (node X1 (node (node X1 X1) X1)) (node X1 (node (node X1 X1) X1))) (node X1 (node (node X1 X1) X1)))))  ->  X0 -/
def c2 (a b : Tr) : Prop := b = (node a (node (node (l (l (r b))) (node (node (l (l (r b))) (l (l (r b)))) (l (l (r b))))) (node (node (node (l (l (r b))) (node (node (l (l (r b))) (l (l (r b)))) (l (l (r b))))) (node (l (l (r b))) (node (node (l (l (r b))) (l (l (r b)))) (l (l (r b)))))) (node (l (l (r b))) (node (node (l (l (r b))) (l (l (r b)))) (l (l (r b))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = X0 ∧ b = (node X0 (node (node X1 (node (node X1 X1) X1)) (node (node (node X1 (node (node X1 X1) X1)) (node X1 (node (node X1 X1) X1))) (node X1 (node (node X1 X1) X1))))) :=
  ⟨a, (l (l (r b))), rfl, h⟩

theorem c2_intro (X0 X1 : Tr) : c2 X0 (node X0 (node (node X1 (node (node X1 X1) X1)) (node (node (node X1 (node (node X1 X1) X1)) (node X1 (node (node X1 X1) X1))) (node X1 (node (node X1 X1) X1))))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 X1) * (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3))))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (node (r a) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))) (node (node (node (r a) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))) (node (r a) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b)))))))) (node (r a) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 X1) ∧ b = (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3)))))) :=
  ⟨(l a), (r a), (l b), (l (r (l (r b)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 X1) (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3)))))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))))))  ->  X1 -/
def c4 (a b : Tr) : Prop := b = (node (l b) (node (node (node a (node (l (r (l (l (r b))))) (node (node (l (r (l (l (r b))))) (l (r (l (l (r b)))))) (l (r (l (l (r b)))))))) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))) (node (node (node (node a (node (l (r (l (l (r b))))) (node (node (l (r (l (l (r b))))) (l (r (l (l (r b)))))) (l (r (l (l (r b)))))))) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))) (node (node a (node (l (r (l (l (r b))))) (node (node (l (r (l (l (r b))))) (l (r (l (l (r b)))))) (l (r (l (l (r b)))))))) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (l (r b))))) (node (node (l (r (l (l (r b))))) (l (r (l (l (r b)))))) (l (r (l (l (r b)))))))) (node (l (r (l (r b)))) (node (node (l (r (l (r b)))) (l (r (l (r b))))) (l (r (l (r b))))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))))) :=
  ⟨a, (l b), (l (r (l (l (r b))))), (l (r (l (r b)))), rfl, h⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 X0 (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r a)) else if c2 a b then a else if c3 a b then (l b) else if c4 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node X0 (node X1 X2)) (node X1 (node X2 (node (node X2 X2) X2))) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 : Tr) (h1 : ¬ c1 X0 (node X0 (node (node X1 (node (node X1 X1) X1)) (node (node (node X1 (node (node X1 X1) X1)) (node X1 (node (node X1 X1) X1))) (node X1 (node (node X1 X1) X1)))))) : op X0 (node X0 (node (node X1 (node (node X1 X1) X1)) (node (node (node X1 (node (node X1 X1) X1)) (node X1 (node (node X1 X1) X1))) (node X1 (node (node X1 X1) X1))))) = X0 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 X1) (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3))))))) (h2 : ¬ c2 (node X0 X1) (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3))))))) : op (node X0 X1) (node X2 (node (node X1 (node X3 (node (node X3 X3) X3))) (node (node (node X1 (node X3 (node (node X3 X3) X3))) (node X1 (node X3 (node (node X3 X3) X3)))) (node X1 (node X3 (node (node X3 X3) X3)))))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 X0 (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))))))) (h2 : ¬ c2 X0 (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))))))) (h3 : ¬ c3 X0 (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))))))) : op X0 (node X1 (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))) (node (node X0 (node X2 (node (node X2 X2) X2))) (node X3 (node (node X3 X3) X3)))))) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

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

theorem ref1 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref2 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref3 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref4 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref5 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref7 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref8 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref9 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref10 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref11 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref12 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 (node v2 (node (node v2 v2) v2))) v3)) (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref20 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref21 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref23 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref24 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref31 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v2 (node (node v2 v2) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) v3)) (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref45 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v3 (node (node v3 v3) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref57 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) v4)) (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref58 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref59 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref61 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v4 (node (node v4 v4) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref70 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref71 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref72 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref73 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref75 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref76 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) v5)) (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref77 (v0 v1 : Tr) : ¬ c1 (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref78 (v0 v1 : Tr) : ¬ c2 (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref79 (v0 v1 : Tr) : ¬ c3 (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref80 (v0 v1 : Tr) : ¬ c4 (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref81 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref83 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref84 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref85 (v0 v1 : Tr) : ¬ c1 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref86 (v0 v1 : Tr) : ¬ c2 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref87 (v0 v1 : Tr) : ¬ c3 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref88 (v0 v1 : Tr) : ¬ c4 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref89 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v2)) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v2)) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref91 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v2)) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref92 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v2)) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v1) (node (node v2 (node v1 v3)) (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v1) (node (node v2 (node v1 v3)) (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref95 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref96 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref98 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref99 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref100 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref101 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref102 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref103 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref104 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref105 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref106 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref107 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref108 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref109 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref110 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref111 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref112 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref113 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref114 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref115 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref117 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref118 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref120 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref121 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref122 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref123 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref124 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref125 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref126 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref127 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref129 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref130 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref131 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref132 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref133 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := Tr.node.inj e9.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref134 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref135 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref136 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref137 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref139 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref140 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref141 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref142 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref143 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref144 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref145 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref146 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref147 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref148 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref149 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref150 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref151 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref152 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e14.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref153 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref155 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref156 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref157 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref158 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref159 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref160 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref161 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref163 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref164 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref165 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref167 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref168 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref169 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node (node v4 v4) v4)) (node (node (node v4 (node (node v4 v4) v4)) (node v4 (node (node v4 v4) v4))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref171 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref172 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref174 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref175 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref176 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref177 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref178 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref179 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref180 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref181 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref182 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref183 (v0 v1 : Tr) : ¬ c1 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref184 (v0 v1 : Tr) : ¬ c2 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref185 (v0 v1 : Tr) : ¬ c3 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref186 (v0 v1 : Tr) : ¬ c4 v0 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref187 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v1 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref188 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v1 (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))) (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref189 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref190 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref191 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref192 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref193 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref194 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref195 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref196 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref197 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref198 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref199 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref200 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref201 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v1) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref202 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v1) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref203 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v1) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref204 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v1) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref205 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 v2) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref206 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 v2) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref207 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 v2) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref208 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref209 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref210 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref211 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref212 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref213 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref214 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref215 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref216 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref217 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref218 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref219 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref220 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v1) (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref221 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v1) (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref222 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v1) (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref223 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v1) (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4))))))) (node (node v2 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v1 (node v4 (node (node v4 v4) v4)))) (node v1 (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref224 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref225 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v3 (node (node v3 v3) v3)) (node (node (node v3 (node (node v3 v3) v3)) (node v3 (node (node v3 v3) v3))) (node v3 (node (node v3 v3) v3))))) (node (node v2 (node v4 (node (node v4 v4) v4))) (node (node (node v2 (node v4 (node (node v4 v4) v4))) (node v2 (node v4 (node (node v4 v4) v4)))) (node v2 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref228 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref229 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref230 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref231 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref232 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref233 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref234 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref235 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref236 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref237 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref238 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref239 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v1) (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5))))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref240 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v1) (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5))))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref241 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v1) (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5))))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref242 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v1) (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5))))))) (node (node v2 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v1 (node v5 (node (node v5 v5) v5)))) (node v1 (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref243 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref244 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref245 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 v2) (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node v2 (node v5 (node (node v5 v5) v5))) (node (node (node v2 (node v5 (node (node v5 v5) v5))) (node v2 (node v5 (node (node v5 v5) v5)))) (node v2 (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref246 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref247 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref248 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref249 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref250 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref251 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref252 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref253 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref254 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref255 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref256 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref257 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v4 (node v5 (node (node v5 v5) v5)))) (node v4 (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref258 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 v1) (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6))))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref259 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 v1) (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6))))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref260 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 v1) (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6))))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref261 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 v1) (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6))))))) (node (node v2 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node v6 (node (node v6 v6) v6))) (node (node (node v1 (node v6 (node (node v6 v6) v6))) (node v1 (node v6 (node (node v6 v6) v6)))) (node v1 (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e7.2
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref262 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 v2) (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref263 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 v2) (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref264 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 v2) (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v2 (node v6 (node (node v6 v6) v6))) (node (node (node v2 (node v6 (node (node v6 v6) v6))) (node v2 (node v6 (node (node v6 v6) v6)))) (node v2 (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref265 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref266 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref267 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref268 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref269 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref270 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref271 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref272 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref273 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref274 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref275 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref276 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref277 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v1) (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3))))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref278 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v1) (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3))))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref279 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v1) (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3))))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref280 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v1) (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node (node (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3))))))) (node v2 (node (node v1 (node v3 (node (node v3 v3) v3))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v1 (node v3 (node (node v3 v3) v3)))) (node v1 (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref281 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v1) (node (node v2 v3) (node (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref282 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v1) (node (node v2 v3) (node (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4)))))) (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))) (node v1 (node (node v3 (node v4 (node (node v4 v4) v4))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v3 (node v4 (node (node v4 v4) v4)))) (node v3 (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref283 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref284 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref285 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref286 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref287 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref288 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref289 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref290 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref291 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref292 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref293 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref294 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref295 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref296 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref297 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref298 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref299 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref300 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e14.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref301 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref302 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref303 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref304 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref305 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref306 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref307 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref308 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref309 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref310 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref311 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref312 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref313 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref314 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref315 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref316 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref317 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v1 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v0 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref318 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref319 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := e15.1
  subst e16
  exact absurd (congrArg sz e15.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref320 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node (node v0 (node (node v2 (node (node v2 v2) v2)) (node (node (node v2 (node (node v2 v2) v2)) (node v2 (node (node v2 v2) v2))) (node v2 (node (node v2 v2) v2))))) (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v1 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref321 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref322 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref323 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref324 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref325 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref326 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref327 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref328 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref329 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref330 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref331 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref332 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v3 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref333 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref334 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref335 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref336 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v1 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v0 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref337 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref338 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := e15.1
  subst e16
  have e17 := (e15.2).symm
  subst e17
  have e18 := Tr.node.inj e14.2
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref339 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))) (node (node v0 (node (node v2 (node v3 (node (node v3 v3) v3))) (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v2 (node v3 (node (node v3 v3) v3)))) (node v2 (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5)))) (node (node v1 (node v4 (node (node v4 v4) v4))) (node v5 (node (node v5 v5) v5))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref340 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref341 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref342 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref343 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref344 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref345 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref346 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref347 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref348 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref349 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref350 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref351 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v4 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref352 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref353 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref354 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref355 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v0 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref356 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref357 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := e17.1
  subst e18
  have e19 := Tr.node.inj e17.2
  have e20 := (e19.1).symm
  subst e20
  exact absurd (congrArg sz e19.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref358 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))) (node (node v0 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6)))) (node (node v1 (node v5 (node (node v5 v5) v5))) (node v6 (node (node v6 v6) v6))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref359 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref360 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref361 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref362 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref363 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref364 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref365 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref366 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref367 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref368 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref369 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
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
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref370 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref371 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref372 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref373 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref374 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) (node v1 (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v0 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref375 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v1) (node v2 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref376 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v1) (node v2 (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node (node (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))))) (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))) (node v1 (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4)))) (node (node v2 (node v3 (node (node v3 v3) v3))) (node v4 (node (node v4 v4) v4))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref377 (v0 : Tr) : ¬ c1 (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref378 (v0 : Tr) : ¬ c2 (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref379 (v0 : Tr) : ¬ c3 (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref380 (v0 : Tr) : ¬ c4 (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref381 (v0 : Tr) : ¬ c1 (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref382 (v0 : Tr) : ¬ c2 (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref383 (v0 : Tr) : ¬ c3 (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref384 (v0 : Tr) : ¬ c4 (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref385 (v0 : Tr) : ¬ c1 (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref386 (v0 : Tr) : ¬ c2 (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref387 (v0 : Tr) : ¬ c3 (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref388 (v0 : Tr) : ¬ c4 (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref389 (v0 v1 : Tr) : ¬ c1 v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref390 (v0 v1 : Tr) : ¬ c2 v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref391 (v0 v1 : Tr) : ¬ c3 v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref392 (v0 v1 : Tr) : ¬ c4 v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref393 (v0 v1 : Tr) : ¬ c1 v0 (node v0 (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref394 (v0 : Tr) : ¬ c1 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref395 (v0 : Tr) : ¬ c2 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref396 (v0 : Tr) : ¬ c3 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref397 (v0 : Tr) : ¬ c4 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref398 (v0 : Tr) : ¬ c1 (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref399 (v0 : Tr) : ¬ c2 (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref400 (v0 : Tr) : ¬ c3 (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref401 (v0 : Tr) : ¬ c4 (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref402 (v0 : Tr) : ¬ c1 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref403 (v0 : Tr) : ¬ c2 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref404 (v0 : Tr) : ¬ c3 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref405 (v0 : Tr) : ¬ c4 (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0)))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) (node (node v0 (node (node v0 v0) v0)) (node (node (node v0 (node (node v0 v0) v0)) (node v0 (node (node v0 v0) v0))) (node v0 (node (node v0 v0) v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref406 (v0 v1 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref407 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref408 (v0 v1 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref409 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref410 (v0 v1 : Tr) : ¬ c1 v0 (node v0 (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1)))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))) (node (node v1 (node (node v1 v1) v1)) (node (node (node v1 (node (node v1 v1) v1)) (node v1 (node (node v1 v1) v1))) (node v1 (node (node v1 v1) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref411 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref412 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref413 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref414 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref415 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref416 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref417 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref418 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref419 (v0 v1 : Tr) : ¬ c1 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref420 (v0 v1 : Tr) : ¬ c2 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref421 (v0 v1 : Tr) : ¬ c3 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref422 (v0 v1 : Tr) : ¬ c4 (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v0 (node v1 (node (node v1 v1) v1)))) (node v0 (node v1 (node (node v1 v1) v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref423 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref424 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref425 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref426 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref427 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v0 (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v1 (node v2 (node (node v2 v2) v2)))) (node v1 (node v2 (node (node v2 v2) v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref428 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref429 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref430 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref431 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref432 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref433 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref434 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref435 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref436 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref437 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref438 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref439 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))) (node (node v0 (node v1 (node (node v1 v1) v1))) (node v2 (node (node v2 v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref440 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref441 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref442 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref443 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref444 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))) (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))) (node (node v1 (node v2 (node (node v2 v2) v2))) (node v3 (node (node v3 v3) v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref445 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref446 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref447 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref448 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref449 (v0 : Tr) : ¬ c1 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref450 (v0 : Tr) : ¬ c2 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref451 (v0 : Tr) : ¬ c3 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref452 (v0 : Tr) : ¬ c4 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref453 (v0 : Tr) : ¬ c1 v0 (node (node v0 v0) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref454 (v0 : Tr) : ¬ c2 v0 (node (node v0 v0) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref455 (v0 : Tr) : ¬ c3 v0 (node (node v0 v0) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref456 (v0 : Tr) : ¬ c4 v0 (node (node v0 v0) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref457 (v0 v1 : Tr) : ¬ c1 v0 (node v1 (node (node v1 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref458 (v0 v1 : Tr) : ¬ c2 v0 (node v1 (node (node v1 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref459 (v0 v1 : Tr) : ¬ c3 v0 (node v1 (node (node v1 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref460 (v0 v1 : Tr) : ¬ c4 v0 (node v1 (node (node v1 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 p1001 p1002 p1003]
    exact (nf_l (nf_r hv0))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1005 hc1]
    exact hv0
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1006 p1007 p1008 p1009 hc1 hc2]
    exact (nf_l hv1)
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c4_elim hc4
    have e7 := ea
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 v0 p1011 p1012 p1013 hc1 hc2 hc3]
    exact (nf_l hv1)
  rw [op_free hc1 hc2 hc3 hc4]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op v1 (op v0 v2)) (op v0 (op v2 (op (op v2 v2) v2)))) := by
  by_cases hm9 : c1 v0 v2
  · obtain ⟨p1014, p1015, p1016, ea10, eb11⟩ := c1_elim hm9
    have e12 := (ea10).symm
    subst e12
    have e13 := (eb11).symm
    subst e13
    rw [op_c1 p1014 p1015 p1016]
    by_cases hm14 : c1 v1 p1015
    · obtain ⟨p1017, p1018, p1019, ea15, eb16⟩ := c1_elim hm14
      have e17 := (ea15).symm
      subst e17
      have e18 := (eb16).symm
      subst e18
      rw [op_c1 p1017 p1018 p1019]
      have hn19 := ref1 p1018 p1019 p1016
      have hn20 := ref2 p1018 p1019 p1016
      have hn21 := ref3 p1018 p1019 p1016
      have hn22 := ref4 p1018 p1019 p1016
      rw [op_free hn19 hn20 hn21 hn22]
      have hn23 := ref5 p1018 p1019 p1016
      have hn24 := ref6 p1018 p1019 p1016
      have hn25 := ref7 p1018 p1019 p1016
      have hn26 := ref8 p1018 p1019 p1016
      rw [op_free hn23 hn24 hn25 hn26]
      have hn27 := ref9 p1018 p1019 p1016
      have hn28 := ref10 p1018 p1019 p1016
      have hn29 := ref11 p1018 p1019 p1016
      have hn30 := ref12 p1018 p1019 p1016
      rw [op_free hn27 hn28 hn29 hn30]
      have hn31 := ref13 p1014 p1018 p1019 p1016
      have hn32 := ref14 p1014 p1018 p1019 p1016
      have hn33 := ref15 p1014 p1018 p1019 p1016
      have hn34 := ref16 p1014 p1018 p1019 p1016
      rw [op_free hn31 hn32 hn33 hn34]
      have hn35 := ref17 p1018 p1014 p1019 p1016
      have hn36 := ref18 p1018 p1014 p1019 p1016
      have hn37 := ref19 p1018 p1014 p1019 p1016
      rw [op_c4 p1018 (node p1014 (node (node p1018 (node p1019 (node (node p1019 p1019) p1019))) p1016)) p1019 p1016 hn35 hn36 hn37]
    by_cases hm38 : c2 v1 p1015
    · obtain ⟨p1020, p1021, ea39, eb40⟩ := c2_elim hm38
      have e41 := ea39
      subst e41
      have e42 := (eb40).symm
      subst e42
      rw [op_c2 v1 p1021 hm14]
      have hn43 := ref20 v1 p1021 p1016
      have hn44 := ref21 v1 p1021 p1016
      have hn45 := ref22 v1 p1021 p1016
      have hn46 := ref23 v1 p1021 p1016
      rw [op_free hn43 hn44 hn45 hn46]
      have hn47 := ref24 v1 p1021 p1016
      have hn48 := ref25 v1 p1021 p1016
      have hn49 := ref26 v1 p1021 p1016
      have hn50 := ref27 v1 p1021 p1016
      rw [op_free hn47 hn48 hn49 hn50]
      have hn51 := ref28 v1 p1021 p1016
      have hn52 := ref29 v1 p1021 p1016
      have hn53 := ref30 v1 p1021 p1016
      have hn54 := ref31 v1 p1021 p1016
      rw [op_free hn51 hn52 hn53 hn54]
      have hn55 := ref32 p1014 v1 p1021 p1016
      have hn56 := ref33 p1014 v1 p1021 p1016
      have hn57 := ref34 p1014 v1 p1021 p1016
      have hn58 := ref35 p1014 v1 p1021 p1016
      rw [op_free hn55 hn56 hn57 hn58]
      have hn59 := ref36 v1 p1014 p1021 p1016
      have hn60 := ref37 v1 p1014 p1021 p1016
      have hn61 := ref38 v1 p1014 p1021 p1016
      rw [op_c4 v1 (node p1014 (node (node v1 (node (node p1021 (node (node p1021 p1021) p1021)) (node (node (node p1021 (node (node p1021 p1021) p1021)) (node p1021 (node (node p1021 p1021) p1021))) (node p1021 (node (node p1021 p1021) p1021))))) p1016)) (node p1021 (node (node p1021 p1021) p1021)) p1016 hn59 hn60 hn61]
    by_cases hm62 : c3 v1 p1015
    · obtain ⟨p1022, p1023, p1024, p1025, ea63, eb64⟩ := c3_elim hm62
      have e65 := (ea63).symm
      subst e65
      have e66 := (eb64).symm
      subst e66
      rw [op_c3 p1022 p1023 p1024 p1025 hm14 hm38]
      have hn67 := ref39 p1024 p1023 p1025 p1016
      have hn68 := ref40 p1024 p1023 p1025 p1016
      have hn69 := ref41 p1024 p1023 p1025 p1016
      have hn70 := ref42 p1024 p1023 p1025 p1016
      rw [op_free hn67 hn68 hn69 hn70]
      have hn71 := ref43 p1024 p1023 p1025 p1016
      have hn72 := ref44 p1024 p1023 p1025 p1016
      have hn73 := ref45 p1024 p1023 p1025 p1016
      have hn74 := ref46 p1024 p1023 p1025 p1016
      rw [op_free hn71 hn72 hn73 hn74]
      have hn75 := ref47 p1024 p1023 p1025 p1016
      have hn76 := ref48 p1024 p1023 p1025 p1016
      have hn77 := ref49 p1024 p1023 p1025 p1016
      have hn78 := ref50 p1024 p1023 p1025 p1016
      rw [op_free hn75 hn76 hn77 hn78]
      have hn79 := ref51 p1014 p1024 p1023 p1025 p1016
      have hn80 := ref52 p1014 p1024 p1023 p1025 p1016
      have hn81 := ref53 p1014 p1024 p1023 p1025 p1016
      have hn82 := ref54 p1014 p1024 p1023 p1025 p1016
      rw [op_free hn79 hn80 hn81 hn82]
      have hn83 := ref55 p1024 p1014 p1023 p1025 p1016
      have hn84 := ref56 p1024 p1014 p1023 p1025 p1016
      have hn85 := ref57 p1024 p1014 p1023 p1025 p1016
      rw [op_c4 p1024 (node p1014 (node (node p1024 (node (node p1023 (node p1025 (node (node p1025 p1025) p1025))) (node (node (node p1023 (node p1025 (node (node p1025 p1025) p1025))) (node p1023 (node p1025 (node (node p1025 p1025) p1025)))) (node p1023 (node p1025 (node (node p1025 p1025) p1025)))))) p1016)) (node p1023 (node p1025 (node (node p1025 p1025) p1025))) p1016 hn83 hn84 hn85]
    by_cases hm86 : c4 v1 p1015
    · obtain ⟨p1026, p1027, p1028, p1029, ea87, eb88⟩ := c4_elim hm86
      have e89 := ea87
      subst e89
      have e90 := (eb88).symm
      subst e90
      rw [op_c4 v1 p1027 p1028 p1029 hm14 hm38 hm62]
      have hn91 := ref58 p1027 v1 p1028 p1029 p1016
      have hn92 := ref59 p1027 v1 p1028 p1029 p1016
      have hn93 := ref60 p1027 v1 p1028 p1029 p1016
      have hn94 := ref61 p1027 v1 p1028 p1029 p1016
      rw [op_free hn91 hn92 hn93 hn94]
      have hn95 := ref62 p1027 v1 p1028 p1029 p1016
      have hn96 := ref63 p1027 v1 p1028 p1029 p1016
      have hn97 := ref64 p1027 v1 p1028 p1029 p1016
      have hn98 := ref65 p1027 v1 p1028 p1029 p1016
      rw [op_free hn95 hn96 hn97 hn98]
      have hn99 := ref66 p1027 v1 p1028 p1029 p1016
      have hn100 := ref67 p1027 v1 p1028 p1029 p1016
      have hn101 := ref68 p1027 v1 p1028 p1029 p1016
      have hn102 := ref69 p1027 v1 p1028 p1029 p1016
      rw [op_free hn99 hn100 hn101 hn102]
      have hn103 := ref70 p1014 p1027 v1 p1028 p1029 p1016
      have hn104 := ref71 p1014 p1027 v1 p1028 p1029 p1016
      have hn105 := ref72 p1014 p1027 v1 p1028 p1029 p1016
      have hn106 := ref73 p1014 p1027 v1 p1028 p1029 p1016
      rw [op_free hn103 hn104 hn105 hn106]
      have hn107 := ref74 p1027 p1014 v1 p1028 p1029 p1016
      have hn108 := ref75 p1027 p1014 v1 p1028 p1029 p1016
      have hn109 := ref76 p1027 p1014 v1 p1028 p1029 p1016
      rw [op_c4 p1027 (node p1014 (node (node p1027 (node (node (node v1 (node p1028 (node (node p1028 p1028) p1028))) (node p1029 (node (node p1029 p1029) p1029))) (node (node (node (node v1 (node p1028 (node (node p1028 p1028) p1028))) (node p1029 (node (node p1029 p1029) p1029))) (node (node v1 (node p1028 (node (node p1028 p1028) p1028))) (node p1029 (node (node p1029 p1029) p1029)))) (node (node v1 (node p1028 (node (node p1028 p1028) p1028))) (node p1029 (node (node p1029 p1029) p1029)))))) p1016)) (node (node v1 (node p1028 (node (node p1028 p1028) p1028))) (node p1029 (node (node p1029 p1029) p1029))) p1016 hn107 hn108 hn109]
    rw [op_free hm14 hm38 hm62 hm86]
    have hn110 := ref77 p1015 p1016
    have hn111 := ref78 p1015 p1016
    have hn112 := ref79 p1015 p1016
    have hn113 := ref80 p1015 p1016
    rw [op_free hn110 hn111 hn112 hn113]
    have hn114 := ref81 p1015 p1016
    have hn115 := ref82 p1015 p1016
    have hn116 := ref83 p1015 p1016
    have hn117 := ref84 p1015 p1016
    rw [op_free hn114 hn115 hn116 hn117]
    have hn118 := ref85 p1015 p1016
    have hn119 := ref86 p1015 p1016
    have hn120 := ref87 p1015 p1016
    have hn121 := ref88 p1015 p1016
    rw [op_free hn118 hn119 hn120 hn121]
    have hn122 := ref89 p1014 p1015 p1016
    have hn123 := ref90 p1014 p1015 p1016
    have hn124 := ref91 p1014 p1015 p1016
    have hn125 := ref92 p1014 p1015 p1016
    rw [op_free hn122 hn123 hn124 hn125]
    have hn126 := ref93 v1 p1015 p1014 p1016
    have hn127 := ref94 v1 p1015 p1014 p1016
    rw [op_c3 v1 p1015 (node p1014 (node p1015 p1016)) p1016 hn126 hn127]
  by_cases hm128 : c2 v0 v2
  · obtain ⟨p1030, p1031, ea129, eb130⟩ := c2_elim hm128
    have e131 := ea129
    subst e131
    have e132 := (eb130).symm
    subst e132
    rw [op_c2 v0 p1031 hm9]
    by_cases hm133 : c1 v1 v0
    · obtain ⟨p1032, p1033, p1034, ea134, eb135⟩ := c1_elim hm133
      have e136 := (ea134).symm
      subst e136
      have e137 := (eb135).symm
      subst e137
      rw [op_c1 p1032 p1033 p1034]
      have hn138 := ref95 p1033 p1034 p1031
      have hn139 := ref96 p1033 p1034 p1031
      have hn140 := ref97 p1033 p1034 p1031
      have hn141 := ref98 p1033 p1034 p1031
      rw [op_free hn138 hn139 hn140 hn141]
      have hn142 := ref99 p1033 p1034 p1031
      have hn143 := ref100 p1033 p1034 p1031
      have hn144 := ref101 p1033 p1034 p1031
      have hn145 := ref102 p1033 p1034 p1031
      rw [op_free hn142 hn143 hn144 hn145]
      have hn146 := ref103 p1033 p1034 p1031
      have hn147 := ref104 p1033 p1034 p1031
      have hn148 := ref105 p1033 p1034 p1031
      have hn149 := ref106 p1033 p1034 p1031
      rw [op_free hn146 hn147 hn148 hn149]
      have hn150 := ref107 p1033 p1034 p1031
      have hn151 := ref108 p1033 p1034 p1031
      have hn152 := ref109 p1033 p1034 p1031
      have hn153 := ref110 p1033 p1034 p1031
      rw [op_free hn150 hn151 hn152 hn153]
      have hn154 := ref111 p1033 p1034 p1031
      have hn155 := ref112 p1033 p1034 p1031
      have hn156 := ref113 p1033 p1034 p1031
      rw [op_c4 p1033 (node p1033 (node p1034 (node (node p1034 p1034) p1034))) p1034 (node p1031 (node (node p1031 p1031) p1031)) hn154 hn155 hn156]
    by_cases hm157 : c2 v1 v0
    · obtain ⟨p1035, p1036, ea158, eb159⟩ := c2_elim hm157
      have e160 := ea158
      subst e160
      have e161 := (eb159).symm
      subst e161
      rw [op_c2 v1 p1036 hm133]
      have hn162 := ref114 v1 p1036 p1031
      have hn163 := ref115 v1 p1036 p1031
      have hn164 := ref116 v1 p1036 p1031
      have hn165 := ref117 v1 p1036 p1031
      rw [op_free hn162 hn163 hn164 hn165]
      have hn166 := ref118 v1 p1036 p1031
      have hn167 := ref119 v1 p1036 p1031
      have hn168 := ref120 v1 p1036 p1031
      have hn169 := ref121 v1 p1036 p1031
      rw [op_free hn166 hn167 hn168 hn169]
      have hn170 := ref122 v1 p1036 p1031
      have hn171 := ref123 v1 p1036 p1031
      have hn172 := ref124 v1 p1036 p1031
      have hn173 := ref125 v1 p1036 p1031
      rw [op_free hn170 hn171 hn172 hn173]
      have hn174 := ref126 v1 p1036 p1031
      have hn175 := ref127 v1 p1036 p1031
      have hn176 := ref128 v1 p1036 p1031
      have hn177 := ref129 v1 p1036 p1031
      rw [op_free hn174 hn175 hn176 hn177]
      have hn178 := ref130 v1 p1036 p1031
      have hn179 := ref131 v1 p1036 p1031
      have hn180 := ref132 v1 p1036 p1031
      rw [op_c4 v1 (node v1 (node (node p1036 (node (node p1036 p1036) p1036)) (node (node (node p1036 (node (node p1036 p1036) p1036)) (node p1036 (node (node p1036 p1036) p1036))) (node p1036 (node (node p1036 p1036) p1036))))) (node p1036 (node (node p1036 p1036) p1036)) (node p1031 (node (node p1031 p1031) p1031)) hn178 hn179 hn180]
    by_cases hm181 : c3 v1 v0
    · obtain ⟨p1037, p1038, p1039, p1040, ea182, eb183⟩ := c3_elim hm181
      have e184 := (ea182).symm
      subst e184
      have e185 := (eb183).symm
      subst e185
      rw [op_c3 p1037 p1038 p1039 p1040 hm133 hm157]
      have hn186 := ref133 p1039 p1038 p1040 p1031
      have hn187 := ref134 p1039 p1038 p1040 p1031
      have hn188 := ref135 p1039 p1038 p1040 p1031
      have hn189 := ref136 p1039 p1038 p1040 p1031
      rw [op_free hn186 hn187 hn188 hn189]
      have hn190 := ref137 p1039 p1038 p1040 p1031
      have hn191 := ref138 p1039 p1038 p1040 p1031
      have hn192 := ref139 p1039 p1038 p1040 p1031
      have hn193 := ref140 p1039 p1038 p1040 p1031
      rw [op_free hn190 hn191 hn192 hn193]
      have hn194 := ref141 p1039 p1038 p1040 p1031
      have hn195 := ref142 p1039 p1038 p1040 p1031
      have hn196 := ref143 p1039 p1038 p1040 p1031
      have hn197 := ref144 p1039 p1038 p1040 p1031
      rw [op_free hn194 hn195 hn196 hn197]
      have hn198 := ref145 p1039 p1038 p1040 p1031
      have hn199 := ref146 p1039 p1038 p1040 p1031
      have hn200 := ref147 p1039 p1038 p1040 p1031
      have hn201 := ref148 p1039 p1038 p1040 p1031
      rw [op_free hn198 hn199 hn200 hn201]
      have hn202 := ref149 p1039 p1038 p1040 p1031
      have hn203 := ref150 p1039 p1038 p1040 p1031
      have hn204 := ref151 p1039 p1038 p1040 p1031
      rw [op_c4 p1039 (node p1039 (node (node p1038 (node p1040 (node (node p1040 p1040) p1040))) (node (node (node p1038 (node p1040 (node (node p1040 p1040) p1040))) (node p1038 (node p1040 (node (node p1040 p1040) p1040)))) (node p1038 (node p1040 (node (node p1040 p1040) p1040)))))) (node p1038 (node p1040 (node (node p1040 p1040) p1040))) (node p1031 (node (node p1031 p1031) p1031)) hn202 hn203 hn204]
    by_cases hm205 : c4 v1 v0
    · obtain ⟨p1041, p1042, p1043, p1044, ea206, eb207⟩ := c4_elim hm205
      have e208 := ea206
      subst e208
      have e209 := (eb207).symm
      subst e209
      rw [op_c4 v1 p1042 p1043 p1044 hm133 hm157 hm181]
      have hn210 := ref152 p1042 v1 p1043 p1044 p1031
      have hn211 := ref153 p1042 v1 p1043 p1044 p1031
      have hn212 := ref154 p1042 v1 p1043 p1044 p1031
      have hn213 := ref155 p1042 v1 p1043 p1044 p1031
      rw [op_free hn210 hn211 hn212 hn213]
      have hn214 := ref156 p1042 v1 p1043 p1044 p1031
      have hn215 := ref157 p1042 v1 p1043 p1044 p1031
      have hn216 := ref158 p1042 v1 p1043 p1044 p1031
      have hn217 := ref159 p1042 v1 p1043 p1044 p1031
      rw [op_free hn214 hn215 hn216 hn217]
      have hn218 := ref160 p1042 v1 p1043 p1044 p1031
      have hn219 := ref161 p1042 v1 p1043 p1044 p1031
      have hn220 := ref162 p1042 v1 p1043 p1044 p1031
      have hn221 := ref163 p1042 v1 p1043 p1044 p1031
      rw [op_free hn218 hn219 hn220 hn221]
      have hn222 := ref164 p1042 v1 p1043 p1044 p1031
      have hn223 := ref165 p1042 v1 p1043 p1044 p1031
      have hn224 := ref166 p1042 v1 p1043 p1044 p1031
      have hn225 := ref167 p1042 v1 p1043 p1044 p1031
      rw [op_free hn222 hn223 hn224 hn225]
      have hn226 := ref168 p1042 v1 p1043 p1044 p1031
      have hn227 := ref169 p1042 v1 p1043 p1044 p1031
      have hn228 := ref170 p1042 v1 p1043 p1044 p1031
      rw [op_c4 p1042 (node p1042 (node (node (node v1 (node p1043 (node (node p1043 p1043) p1043))) (node p1044 (node (node p1044 p1044) p1044))) (node (node (node (node v1 (node p1043 (node (node p1043 p1043) p1043))) (node p1044 (node (node p1044 p1044) p1044))) (node (node v1 (node p1043 (node (node p1043 p1043) p1043))) (node p1044 (node (node p1044 p1044) p1044)))) (node (node v1 (node p1043 (node (node p1043 p1043) p1043))) (node p1044 (node (node p1044 p1044) p1044)))))) (node (node v1 (node p1043 (node (node p1043 p1043) p1043))) (node p1044 (node (node p1044 p1044) p1044))) (node p1031 (node (node p1031 p1031) p1031)) hn226 hn227 hn228]
    rw [op_free hm133 hm157 hm181 hm205]
    have hn229 := ref171 v0 p1031
    have hn230 := ref172 v0 p1031
    have hn231 := ref173 v0 p1031
    have hn232 := ref174 v0 p1031
    rw [op_free hn229 hn230 hn231 hn232]
    have hn233 := ref175 v0 p1031
    have hn234 := ref176 v0 p1031
    have hn235 := ref177 v0 p1031
    have hn236 := ref178 v0 p1031
    rw [op_free hn233 hn234 hn235 hn236]
    have hn237 := ref179 v0 p1031
    have hn238 := ref180 v0 p1031
    have hn239 := ref181 v0 p1031
    have hn240 := ref182 v0 p1031
    rw [op_free hn237 hn238 hn239 hn240]
    have hn241 := ref183 v0 p1031
    have hn242 := ref184 v0 p1031
    have hn243 := ref185 v0 p1031
    have hn244 := ref186 v0 p1031
    rw [op_free hn241 hn242 hn243 hn244]
    have hn245 := ref187 v1 v0 p1031
    have hn246 := ref188 v1 v0 p1031
    rw [op_c3 v1 v0 v0 (node p1031 (node (node p1031 p1031) p1031)) hn245 hn246]
  by_cases hm247 : c3 v0 v2
  · obtain ⟨p1045, p1046, p1047, p1048, ea248, eb249⟩ := c3_elim hm247
    have e250 := (ea248).symm
    subst e250
    have e251 := (eb249).symm
    subst e251
    rw [op_c3 p1045 p1046 p1047 p1048 hm9 hm128]
    by_cases hm252 : c1 v1 p1047
    · obtain ⟨p1049, p1050, p1051, ea253, eb254⟩ := c1_elim hm252
      have e255 := (ea253).symm
      subst e255
      have e256 := (eb254).symm
      subst e256
      rw [op_c1 p1049 p1050 p1051]
      have hn257 := ref189 p1050 p1051 p1046 p1048
      have hn258 := ref190 p1050 p1051 p1046 p1048
      have hn259 := ref191 p1050 p1051 p1046 p1048
      have hn260 := ref192 p1050 p1051 p1046 p1048
      rw [op_free hn257 hn258 hn259 hn260]
      have hn261 := ref193 p1050 p1051 p1046 p1048
      have hn262 := ref194 p1050 p1051 p1046 p1048
      have hn263 := ref195 p1050 p1051 p1046 p1048
      have hn264 := ref196 p1050 p1051 p1046 p1048
      rw [op_free hn261 hn262 hn263 hn264]
      have hn265 := ref197 p1050 p1051 p1046 p1048
      have hn266 := ref198 p1050 p1051 p1046 p1048
      have hn267 := ref199 p1050 p1051 p1046 p1048
      have hn268 := ref200 p1050 p1051 p1046 p1048
      rw [op_free hn265 hn266 hn267 hn268]
      have hn269 := ref201 p1045 p1046 p1050 p1051 p1048
      have hn270 := ref202 p1045 p1046 p1050 p1051 p1048
      have hn271 := ref203 p1045 p1046 p1050 p1051 p1048
      have hn272 := ref204 p1045 p1046 p1050 p1051 p1048
      rw [op_free hn269 hn270 hn271 hn272]
      have hn273 := ref205 p1050 p1045 p1046 p1051 p1048
      have hn274 := ref206 p1050 p1045 p1046 p1051 p1048
      have hn275 := ref207 p1050 p1045 p1046 p1051 p1048
      rw [op_c4 p1050 (node p1045 p1046) p1051 (node p1046 (node p1048 (node (node p1048 p1048) p1048))) hn273 hn274 hn275]
    by_cases hm276 : c2 v1 p1047
    · obtain ⟨p1052, p1053, ea277, eb278⟩ := c2_elim hm276
      have e279 := ea277
      subst e279
      have e280 := (eb278).symm
      subst e280
      rw [op_c2 v1 p1053 hm252]
      have hn281 := ref208 v1 p1053 p1046 p1048
      have hn282 := ref209 v1 p1053 p1046 p1048
      have hn283 := ref210 v1 p1053 p1046 p1048
      have hn284 := ref211 v1 p1053 p1046 p1048
      rw [op_free hn281 hn282 hn283 hn284]
      have hn285 := ref212 v1 p1053 p1046 p1048
      have hn286 := ref213 v1 p1053 p1046 p1048
      have hn287 := ref214 v1 p1053 p1046 p1048
      have hn288 := ref215 v1 p1053 p1046 p1048
      rw [op_free hn285 hn286 hn287 hn288]
      have hn289 := ref216 v1 p1053 p1046 p1048
      have hn290 := ref217 v1 p1053 p1046 p1048
      have hn291 := ref218 v1 p1053 p1046 p1048
      have hn292 := ref219 v1 p1053 p1046 p1048
      rw [op_free hn289 hn290 hn291 hn292]
      have hn293 := ref220 p1045 p1046 v1 p1053 p1048
      have hn294 := ref221 p1045 p1046 v1 p1053 p1048
      have hn295 := ref222 p1045 p1046 v1 p1053 p1048
      have hn296 := ref223 p1045 p1046 v1 p1053 p1048
      rw [op_free hn293 hn294 hn295 hn296]
      have hn297 := ref224 v1 p1045 p1046 p1053 p1048
      have hn298 := ref225 v1 p1045 p1046 p1053 p1048
      have hn299 := ref226 v1 p1045 p1046 p1053 p1048
      rw [op_c4 v1 (node p1045 p1046) (node p1053 (node (node p1053 p1053) p1053)) (node p1046 (node p1048 (node (node p1048 p1048) p1048))) hn297 hn298 hn299]
    by_cases hm300 : c3 v1 p1047
    · obtain ⟨p1054, p1055, p1056, p1057, ea301, eb302⟩ := c3_elim hm300
      have e303 := (ea301).symm
      subst e303
      have e304 := (eb302).symm
      subst e304
      rw [op_c3 p1054 p1055 p1056 p1057 hm252 hm276]
      have hn305 := ref227 p1056 p1055 p1057 p1046 p1048
      have hn306 := ref228 p1056 p1055 p1057 p1046 p1048
      have hn307 := ref229 p1056 p1055 p1057 p1046 p1048
      have hn308 := ref230 p1056 p1055 p1057 p1046 p1048
      rw [op_free hn305 hn306 hn307 hn308]
      have hn309 := ref231 p1056 p1055 p1057 p1046 p1048
      have hn310 := ref232 p1056 p1055 p1057 p1046 p1048
      have hn311 := ref233 p1056 p1055 p1057 p1046 p1048
      have hn312 := ref234 p1056 p1055 p1057 p1046 p1048
      rw [op_free hn309 hn310 hn311 hn312]
      have hn313 := ref235 p1056 p1055 p1057 p1046 p1048
      have hn314 := ref236 p1056 p1055 p1057 p1046 p1048
      have hn315 := ref237 p1056 p1055 p1057 p1046 p1048
      have hn316 := ref238 p1056 p1055 p1057 p1046 p1048
      rw [op_free hn313 hn314 hn315 hn316]
      have hn317 := ref239 p1045 p1046 p1056 p1055 p1057 p1048
      have hn318 := ref240 p1045 p1046 p1056 p1055 p1057 p1048
      have hn319 := ref241 p1045 p1046 p1056 p1055 p1057 p1048
      have hn320 := ref242 p1045 p1046 p1056 p1055 p1057 p1048
      rw [op_free hn317 hn318 hn319 hn320]
      have hn321 := ref243 p1056 p1045 p1046 p1055 p1057 p1048
      have hn322 := ref244 p1056 p1045 p1046 p1055 p1057 p1048
      have hn323 := ref245 p1056 p1045 p1046 p1055 p1057 p1048
      rw [op_c4 p1056 (node p1045 p1046) (node p1055 (node p1057 (node (node p1057 p1057) p1057))) (node p1046 (node p1048 (node (node p1048 p1048) p1048))) hn321 hn322 hn323]
    by_cases hm324 : c4 v1 p1047
    · obtain ⟨p1058, p1059, p1060, p1061, ea325, eb326⟩ := c4_elim hm324
      have e327 := ea325
      subst e327
      have e328 := (eb326).symm
      subst e328
      rw [op_c4 v1 p1059 p1060 p1061 hm252 hm276 hm300]
      have hn329 := ref246 p1059 v1 p1060 p1061 p1046 p1048
      have hn330 := ref247 p1059 v1 p1060 p1061 p1046 p1048
      have hn331 := ref248 p1059 v1 p1060 p1061 p1046 p1048
      have hn332 := ref249 p1059 v1 p1060 p1061 p1046 p1048
      rw [op_free hn329 hn330 hn331 hn332]
      have hn333 := ref250 p1059 v1 p1060 p1061 p1046 p1048
      have hn334 := ref251 p1059 v1 p1060 p1061 p1046 p1048
      have hn335 := ref252 p1059 v1 p1060 p1061 p1046 p1048
      have hn336 := ref253 p1059 v1 p1060 p1061 p1046 p1048
      rw [op_free hn333 hn334 hn335 hn336]
      have hn337 := ref254 p1059 v1 p1060 p1061 p1046 p1048
      have hn338 := ref255 p1059 v1 p1060 p1061 p1046 p1048
      have hn339 := ref256 p1059 v1 p1060 p1061 p1046 p1048
      have hn340 := ref257 p1059 v1 p1060 p1061 p1046 p1048
      rw [op_free hn337 hn338 hn339 hn340]
      have hn341 := ref258 p1045 p1046 p1059 v1 p1060 p1061 p1048
      have hn342 := ref259 p1045 p1046 p1059 v1 p1060 p1061 p1048
      have hn343 := ref260 p1045 p1046 p1059 v1 p1060 p1061 p1048
      have hn344 := ref261 p1045 p1046 p1059 v1 p1060 p1061 p1048
      rw [op_free hn341 hn342 hn343 hn344]
      have hn345 := ref262 p1059 p1045 p1046 v1 p1060 p1061 p1048
      have hn346 := ref263 p1059 p1045 p1046 v1 p1060 p1061 p1048
      have hn347 := ref264 p1059 p1045 p1046 v1 p1060 p1061 p1048
      rw [op_c4 p1059 (node p1045 p1046) (node (node v1 (node p1060 (node (node p1060 p1060) p1060))) (node p1061 (node (node p1061 p1061) p1061))) (node p1046 (node p1048 (node (node p1048 p1048) p1048))) hn345 hn346 hn347]
    rw [op_free hm252 hm276 hm300 hm324]
    have hn348 := ref265 p1047 p1046 p1048
    have hn349 := ref266 p1047 p1046 p1048
    have hn350 := ref267 p1047 p1046 p1048
    have hn351 := ref268 p1047 p1046 p1048
    rw [op_free hn348 hn349 hn350 hn351]
    have hn352 := ref269 p1047 p1046 p1048
    have hn353 := ref270 p1047 p1046 p1048
    have hn354 := ref271 p1047 p1046 p1048
    have hn355 := ref272 p1047 p1046 p1048
    rw [op_free hn352 hn353 hn354 hn355]
    have hn356 := ref273 p1047 p1046 p1048
    have hn357 := ref274 p1047 p1046 p1048
    have hn358 := ref275 p1047 p1046 p1048
    have hn359 := ref276 p1047 p1046 p1048
    rw [op_free hn356 hn357 hn358 hn359]
    have hn360 := ref277 p1045 p1046 p1047 p1048
    have hn361 := ref278 p1045 p1046 p1047 p1048
    have hn362 := ref279 p1045 p1046 p1047 p1048
    have hn363 := ref280 p1045 p1046 p1047 p1048
    rw [op_free hn360 hn361 hn362 hn363]
    have hn364 := ref281 v1 p1047 p1045 p1046 p1048
    have hn365 := ref282 v1 p1047 p1045 p1046 p1048
    rw [op_c3 v1 p1047 (node p1045 p1046) (node p1046 (node p1048 (node (node p1048 p1048) p1048))) hn364 hn365]
  by_cases hm366 : c4 v0 v2
  · obtain ⟨p1062, p1063, p1064, p1065, ea367, eb368⟩ := c4_elim hm366
    have e369 := ea367
    subst e369
    have e370 := (eb368).symm
    subst e370
    rw [op_c4 v0 p1063 p1064 p1065 hm9 hm128 hm247]
    by_cases hm371 : c1 v1 p1063
    · obtain ⟨p1066, p1067, p1068, ea372, eb373⟩ := c1_elim hm371
      have e374 := (ea372).symm
      subst e374
      have e375 := (eb373).symm
      subst e375
      rw [op_c1 p1066 p1067 p1068]
      have hn376 := ref283 p1067 p1068 v0 p1064 p1065
      have hn377 := ref284 p1067 p1068 v0 p1064 p1065
      have hn378 := ref285 p1067 p1068 v0 p1064 p1065
      have hn379 := ref286 p1067 p1068 v0 p1064 p1065
      rw [op_free hn376 hn377 hn378 hn379]
      have hn380 := ref287 p1067 p1068 v0 p1064 p1065
      have hn381 := ref288 p1067 p1068 v0 p1064 p1065
      have hn382 := ref289 p1067 p1068 v0 p1064 p1065
      have hn383 := ref290 p1067 p1068 v0 p1064 p1065
      rw [op_free hn380 hn381 hn382 hn383]
      have hn384 := ref291 p1067 p1068 v0 p1064 p1065
      have hn385 := ref292 p1067 p1068 v0 p1064 p1065
      have hn386 := ref293 p1067 p1068 v0 p1064 p1065
      have hn387 := ref294 p1067 p1068 v0 p1064 p1065
      rw [op_free hn384 hn385 hn386 hn387]
      have hn388 := ref295 v0 p1067 p1068 p1064 p1065
      have hn389 := ref296 v0 p1067 p1068 p1064 p1065
      have hn390 := ref297 v0 p1067 p1068 p1064 p1065
      have hn391 := ref298 v0 p1067 p1068 p1064 p1065
      rw [op_free hn388 hn389 hn390 hn391]
      have hn392 := ref299 p1067 v0 p1068 p1064 p1065
      have hn393 := ref300 p1067 v0 p1068 p1064 p1065
      have hn394 := ref301 p1067 v0 p1068 p1064 p1065
      rw [op_c4 p1067 v0 p1068 (node (node v0 (node p1064 (node (node p1064 p1064) p1064))) (node p1065 (node (node p1065 p1065) p1065))) hn392 hn393 hn394]
    by_cases hm395 : c2 v1 p1063
    · obtain ⟨p1069, p1070, ea396, eb397⟩ := c2_elim hm395
      have e398 := ea396
      subst e398
      have e399 := (eb397).symm
      subst e399
      rw [op_c2 v1 p1070 hm371]
      have hn400 := ref302 v1 p1070 v0 p1064 p1065
      have hn401 := ref303 v1 p1070 v0 p1064 p1065
      have hn402 := ref304 v1 p1070 v0 p1064 p1065
      have hn403 := ref305 v1 p1070 v0 p1064 p1065
      rw [op_free hn400 hn401 hn402 hn403]
      have hn404 := ref306 v1 p1070 v0 p1064 p1065
      have hn405 := ref307 v1 p1070 v0 p1064 p1065
      have hn406 := ref308 v1 p1070 v0 p1064 p1065
      have hn407 := ref309 v1 p1070 v0 p1064 p1065
      rw [op_free hn404 hn405 hn406 hn407]
      have hn408 := ref310 v1 p1070 v0 p1064 p1065
      have hn409 := ref311 v1 p1070 v0 p1064 p1065
      have hn410 := ref312 v1 p1070 v0 p1064 p1065
      have hn411 := ref313 v1 p1070 v0 p1064 p1065
      rw [op_free hn408 hn409 hn410 hn411]
      have hn412 := ref314 v0 v1 p1070 p1064 p1065
      have hn413 := ref315 v0 v1 p1070 p1064 p1065
      have hn414 := ref316 v0 v1 p1070 p1064 p1065
      have hn415 := ref317 v0 v1 p1070 p1064 p1065
      rw [op_free hn412 hn413 hn414 hn415]
      have hn416 := ref318 v1 v0 p1070 p1064 p1065
      have hn417 := ref319 v1 v0 p1070 p1064 p1065
      have hn418 := ref320 v1 v0 p1070 p1064 p1065
      rw [op_c4 v1 v0 (node p1070 (node (node p1070 p1070) p1070)) (node (node v0 (node p1064 (node (node p1064 p1064) p1064))) (node p1065 (node (node p1065 p1065) p1065))) hn416 hn417 hn418]
    by_cases hm419 : c3 v1 p1063
    · obtain ⟨p1071, p1072, p1073, p1074, ea420, eb421⟩ := c3_elim hm419
      have e422 := (ea420).symm
      subst e422
      have e423 := (eb421).symm
      subst e423
      rw [op_c3 p1071 p1072 p1073 p1074 hm371 hm395]
      have hn424 := ref321 p1073 p1072 p1074 v0 p1064 p1065
      have hn425 := ref322 p1073 p1072 p1074 v0 p1064 p1065
      have hn426 := ref323 p1073 p1072 p1074 v0 p1064 p1065
      have hn427 := ref324 p1073 p1072 p1074 v0 p1064 p1065
      rw [op_free hn424 hn425 hn426 hn427]
      have hn428 := ref325 p1073 p1072 p1074 v0 p1064 p1065
      have hn429 := ref326 p1073 p1072 p1074 v0 p1064 p1065
      have hn430 := ref327 p1073 p1072 p1074 v0 p1064 p1065
      have hn431 := ref328 p1073 p1072 p1074 v0 p1064 p1065
      rw [op_free hn428 hn429 hn430 hn431]
      have hn432 := ref329 p1073 p1072 p1074 v0 p1064 p1065
      have hn433 := ref330 p1073 p1072 p1074 v0 p1064 p1065
      have hn434 := ref331 p1073 p1072 p1074 v0 p1064 p1065
      have hn435 := ref332 p1073 p1072 p1074 v0 p1064 p1065
      rw [op_free hn432 hn433 hn434 hn435]
      have hn436 := ref333 v0 p1073 p1072 p1074 p1064 p1065
      have hn437 := ref334 v0 p1073 p1072 p1074 p1064 p1065
      have hn438 := ref335 v0 p1073 p1072 p1074 p1064 p1065
      have hn439 := ref336 v0 p1073 p1072 p1074 p1064 p1065
      rw [op_free hn436 hn437 hn438 hn439]
      have hn440 := ref337 p1073 v0 p1072 p1074 p1064 p1065
      have hn441 := ref338 p1073 v0 p1072 p1074 p1064 p1065
      have hn442 := ref339 p1073 v0 p1072 p1074 p1064 p1065
      rw [op_c4 p1073 v0 (node p1072 (node p1074 (node (node p1074 p1074) p1074))) (node (node v0 (node p1064 (node (node p1064 p1064) p1064))) (node p1065 (node (node p1065 p1065) p1065))) hn440 hn441 hn442]
    by_cases hm443 : c4 v1 p1063
    · obtain ⟨p1075, p1076, p1077, p1078, ea444, eb445⟩ := c4_elim hm443
      have e446 := ea444
      subst e446
      have e447 := (eb445).symm
      subst e447
      rw [op_c4 v1 p1076 p1077 p1078 hm371 hm395 hm419]
      have hn448 := ref340 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn449 := ref341 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn450 := ref342 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn451 := ref343 p1076 v1 p1077 p1078 v0 p1064 p1065
      rw [op_free hn448 hn449 hn450 hn451]
      have hn452 := ref344 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn453 := ref345 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn454 := ref346 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn455 := ref347 p1076 v1 p1077 p1078 v0 p1064 p1065
      rw [op_free hn452 hn453 hn454 hn455]
      have hn456 := ref348 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn457 := ref349 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn458 := ref350 p1076 v1 p1077 p1078 v0 p1064 p1065
      have hn459 := ref351 p1076 v1 p1077 p1078 v0 p1064 p1065
      rw [op_free hn456 hn457 hn458 hn459]
      have hn460 := ref352 v0 p1076 v1 p1077 p1078 p1064 p1065
      have hn461 := ref353 v0 p1076 v1 p1077 p1078 p1064 p1065
      have hn462 := ref354 v0 p1076 v1 p1077 p1078 p1064 p1065
      have hn463 := ref355 v0 p1076 v1 p1077 p1078 p1064 p1065
      rw [op_free hn460 hn461 hn462 hn463]
      have hn464 := ref356 p1076 v0 v1 p1077 p1078 p1064 p1065
      have hn465 := ref357 p1076 v0 v1 p1077 p1078 p1064 p1065
      have hn466 := ref358 p1076 v0 v1 p1077 p1078 p1064 p1065
      rw [op_c4 p1076 v0 (node (node v1 (node p1077 (node (node p1077 p1077) p1077))) (node p1078 (node (node p1078 p1078) p1078))) (node (node v0 (node p1064 (node (node p1064 p1064) p1064))) (node p1065 (node (node p1065 p1065) p1065))) hn464 hn465 hn466]
    rw [op_free hm371 hm395 hm419 hm443]
    have hn467 := ref359 p1063 v0 p1064 p1065
    have hn468 := ref360 p1063 v0 p1064 p1065
    have hn469 := ref361 p1063 v0 p1064 p1065
    have hn470 := ref362 p1063 v0 p1064 p1065
    rw [op_free hn467 hn468 hn469 hn470]
    have hn471 := ref363 p1063 v0 p1064 p1065
    have hn472 := ref364 p1063 v0 p1064 p1065
    have hn473 := ref365 p1063 v0 p1064 p1065
    have hn474 := ref366 p1063 v0 p1064 p1065
    rw [op_free hn471 hn472 hn473 hn474]
    have hn475 := ref367 p1063 v0 p1064 p1065
    have hn476 := ref368 p1063 v0 p1064 p1065
    have hn477 := ref369 p1063 v0 p1064 p1065
    have hn478 := ref370 p1063 v0 p1064 p1065
    rw [op_free hn475 hn476 hn477 hn478]
    have hn479 := ref371 v0 p1063 p1064 p1065
    have hn480 := ref372 v0 p1063 p1064 p1065
    have hn481 := ref373 v0 p1063 p1064 p1065
    have hn482 := ref374 v0 p1063 p1064 p1065
    rw [op_free hn479 hn480 hn481 hn482]
    have hn483 := ref375 v1 p1063 v0 p1064 p1065
    have hn484 := ref376 v1 p1063 v0 p1064 p1065
    rw [op_c3 v1 p1063 v0 (node (node v0 (node p1064 (node (node p1064 p1064) p1064))) (node p1065 (node (node p1065 p1065) p1065))) hn483 hn484]
  rw [op_free hm9 hm128 hm247 hm366]
  by_cases hm485 : c1 v1 (node v0 v2)
  · obtain ⟨p1079, p1080, p1081, ea486, eb487⟩ := c1_elim hm485
    have e488 := (ea486).symm
    subst e488
    have e489 := Tr.node.inj eb487
    have e490 := e489.1
    subst e490
    have e491 := (e489.2).symm
    subst e491
    rw [op_c1 p1079 v0 p1081]
    have hn492 := ref377 p1081
    have hn493 := ref378 p1081
    have hn494 := ref379 p1081
    have hn495 := ref380 p1081
    rw [op_free hn492 hn493 hn494 hn495]
    have hn496 := ref381 p1081
    have hn497 := ref382 p1081
    have hn498 := ref383 p1081
    have hn499 := ref384 p1081
    rw [op_free hn496 hn497 hn498 hn499]
    have hn500 := ref385 p1081
    have hn501 := ref386 p1081
    have hn502 := ref387 p1081
    have hn503 := ref388 p1081
    rw [op_free hn500 hn501 hn502 hn503]
    have hn504 := ref389 v0 p1081
    have hn505 := ref390 v0 p1081
    have hn506 := ref391 v0 p1081
    have hn507 := ref392 v0 p1081
    rw [op_free hn504 hn505 hn506 hn507]
    have hn508 := ref393 v0 p1081
    rw [op_c2 v0 p1081 hn508]
  by_cases hm509 : c2 v1 (node v0 v2)
  · obtain ⟨p1082, p1083, ea510, eb511⟩ := c2_elim hm509
    have e512 := ea510
    subst e512
    have e513 := Tr.node.inj eb511
    have e514 := e513.1
    subst e514
    have e515 := (e513.2).symm
    subst e515
    rw [op_c2 v0 p1083 hm485]
    have hn516 := ref394 p1083
    have hn517 := ref395 p1083
    have hn518 := ref396 p1083
    have hn519 := ref397 p1083
    rw [op_free hn516 hn517 hn518 hn519]
    have hn520 := ref398 p1083
    have hn521 := ref399 p1083
    have hn522 := ref400 p1083
    have hn523 := ref401 p1083
    rw [op_free hn520 hn521 hn522 hn523]
    have hn524 := ref402 p1083
    have hn525 := ref403 p1083
    have hn526 := ref404 p1083
    have hn527 := ref405 p1083
    rw [op_free hn524 hn525 hn526 hn527]
    have hn528 := ref406 v0 p1083
    have hn529 := ref407 v0 p1083
    have hn530 := ref408 v0 p1083
    have hn531 := ref409 v0 p1083
    rw [op_free hn528 hn529 hn530 hn531]
    have hn532 := ref410 v0 p1083
    rw [op_c2 v0 (node p1083 (node (node p1083 p1083) p1083)) hn532]
  by_cases hm533 : c3 v1 (node v0 v2)
  · obtain ⟨p1084, p1085, p1086, p1087, ea534, eb535⟩ := c3_elim hm533
    have e536 := (ea534).symm
    subst e536
    have e537 := Tr.node.inj eb535
    have e538 := e537.1
    subst e538
    have e539 := (e537.2).symm
    subst e539
    rw [op_c3 p1084 p1085 v0 p1087 hm485 hm509]
    have hn540 := ref411 p1085 p1087
    have hn541 := ref412 p1085 p1087
    have hn542 := ref413 p1085 p1087
    have hn543 := ref414 p1085 p1087
    rw [op_free hn540 hn541 hn542 hn543]
    have hn544 := ref415 p1085 p1087
    have hn545 := ref416 p1085 p1087
    have hn546 := ref417 p1085 p1087
    have hn547 := ref418 p1085 p1087
    rw [op_free hn544 hn545 hn546 hn547]
    have hn548 := ref419 p1085 p1087
    have hn549 := ref420 p1085 p1087
    have hn550 := ref421 p1085 p1087
    have hn551 := ref422 p1085 p1087
    rw [op_free hn548 hn549 hn550 hn551]
    have hn552 := ref423 v0 p1085 p1087
    have hn553 := ref424 v0 p1085 p1087
    have hn554 := ref425 v0 p1085 p1087
    have hn555 := ref426 v0 p1085 p1087
    rw [op_free hn552 hn553 hn554 hn555]
    have hn556 := ref427 v0 p1085 p1087
    rw [op_c2 v0 (node p1085 (node p1087 (node (node p1087 p1087) p1087))) hn556]
  by_cases hm557 : c4 v1 (node v0 v2)
  · obtain ⟨p1088, p1089, p1090, p1091, ea558, eb559⟩ := c4_elim hm557
    have e560 := ea558
    subst e560
    have e561 := Tr.node.inj eb559
    have e562 := e561.1
    subst e562
    have e563 := (e561.2).symm
    subst e563
    rw [op_c4 v1 v0 p1090 p1091 hm485 hm509 hm533]
    have hn564 := ref428 v1 p1090 p1091
    have hn565 := ref429 v1 p1090 p1091
    have hn566 := ref430 v1 p1090 p1091
    have hn567 := ref431 v1 p1090 p1091
    rw [op_free hn564 hn565 hn566 hn567]
    have hn568 := ref432 v1 p1090 p1091
    have hn569 := ref433 v1 p1090 p1091
    have hn570 := ref434 v1 p1090 p1091
    have hn571 := ref435 v1 p1090 p1091
    rw [op_free hn568 hn569 hn570 hn571]
    have hn572 := ref436 v1 p1090 p1091
    have hn573 := ref437 v1 p1090 p1091
    have hn574 := ref438 v1 p1090 p1091
    have hn575 := ref439 v1 p1090 p1091
    rw [op_free hn572 hn573 hn574 hn575]
    have hn576 := ref440 v0 v1 p1090 p1091
    have hn577 := ref441 v0 v1 p1090 p1091
    have hn578 := ref442 v0 v1 p1090 p1091
    have hn579 := ref443 v0 v1 p1090 p1091
    rw [op_free hn576 hn577 hn578 hn579]
    have hn580 := ref444 v0 v1 p1090 p1091
    rw [op_c2 v0 (node (node v1 (node p1090 (node (node p1090 p1090) p1090))) (node p1091 (node (node p1091 p1091) p1091))) hn580]
  rw [op_free hm485 hm509 hm533 hm557]
  have hn581 := ref445 v2
  have hn582 := ref446 v2
  have hn583 := ref447 v2
  have hn584 := ref448 v2
  rw [op_free hn581 hn582 hn583 hn584]
  have hn585 := ref449 v2
  have hn586 := ref450 v2
  have hn587 := ref451 v2
  have hn588 := ref452 v2
  rw [op_free hn585 hn586 hn587 hn588]
  have hn589 := ref453 v2
  have hn590 := ref454 v2
  have hn591 := ref455 v2
  have hn592 := ref456 v2
  rw [op_free hn589 hn590 hn591 hn592]
  have hn593 := ref457 v0 v2
  have hn594 := ref458 v0 v2
  have hn595 := ref459 v0 v2
  have hn596 := ref460 v0 v2
  rw [op_free hn593 hn594 hn595 hn596]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop v1 (mop v0 v2)) (mop v0 (mop v2 (mop (mop v2 v2) v2)))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (y*(x*z))*(x*(z*((z*z)*z)))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f v1 (f v0 v2)) (f v0 (f v2 (f (f v2 v2) v2)))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A9677577a70

#print axioms MDLab.TM10.A9677577a70.model
