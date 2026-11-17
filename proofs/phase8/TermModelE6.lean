/-!
# A term model for the artifact  x = (((y*y)*z)*(y*(x*x)))*y   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for a ledger artifact (open entry H2367 of the hard tier).  Vampire's saturated set has two
unit equations; read as rules:
    R1   (((Y*Y)*Z)*(Y*(X*X))) * Y   ->  X
    R2   (((P*P)*W)*X') * P          ->  x      where  P = (((x*x)*(x*x))*Y)*((x*x)*(X'*X'))
Model: all binary trees; product = R1, else R2, else the node.  In the law only the product y*(x*x) can trigger a
rule (R1, when y = (((x*x)*(x*x))*Z')*((x*x)*(X'*X')), with value X'); then the outer product triggers R2.
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E6

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

def l : Tr → Tr
  | node a _ => a
  | t => t

def r : Tr → Tr
  | node _ b => b
  | t => t

/-- R1 applies to (a, b): a = ((b*b)*Z)*(b*(X*X)) -/
def c1 (a b : Tr) : Prop :=
  a = node (node (node b b) (r (l a))) (node b (node (l (r (r a))) (l (r (r a)))))

/-- R2 applies to (a, b): a = ((b*b)*W)*X', b = (((x*x)*(x*x))*Y)*((x*x)*(X'*X')) -/
def c2 (a b : Tr) : Prop :=
  a = node (node (node b b) (r (l a))) (r a) ∧
  b = node (node (node (l (r b)) (l (r b))) (r (l b))) (node (l (r b)) (node (r a) (r a))) ∧
  l (r b) = node (l (l (r b))) (l (l (r b)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance
instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

def op (a b : Tr) : Tr := if c1 a b then l (r (r a)) else if c2 a b then l (l (r b)) else node a b

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ Z X, a = node (node (node b b) Z) (node b (node X X)) :=
  ⟨r (l a), l (r (r a)), h⟩

theorem c2_elim {a b : Tr} (h : c2 a b) :
    ∃ W X' x Y, a = node (node (node b b) W) X' ∧
      b = node (node (node (node x x) (node x x)) Y) (node (node x x) (node X' X')) := by
  refine ⟨r (l a), r a, l (l (r b)), r (l b), h.1, ?_⟩
  rw [← h.2.2]
  exact h.2.1

theorem c1_intro (Z X b : Tr) : c1 (node (node (node b b) Z) (node b (node X X))) b := by
  simp [c1, l, r]

theorem c2_intro (W X' x Y : Tr) :
    c2 (node (node (node (node (node (node (node x x) (node x x)) Y) (node (node x x) (node X' X')))
          (node (node (node (node x x) (node x x)) Y) (node (node x x) (node X' X')))) W) X')
       (node (node (node (node x x) (node x x)) Y) (node (node x x) (node X' X'))) := by
  simp [c2, l, r]

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h : c1 a b) : op a b = l (r (r a)) := by
  simp [op, h]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = l (l (r b)) := by
  simp [op, h1, h2]

macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz] at hsz; omega))

/-! ### y*y, (y*y)*z and x*x are free -/

theorem p1a (y : Tr) : ¬ c1 y y := by
  intro h
  obtain ⟨Z, X, ea⟩ := c1_elim h
  szc ea

theorem p1b (y : Tr) : ¬ c2 y y := by
  intro h
  obtain ⟨W, X', x, Y, ea, _⟩ := c2_elim h
  szc ea

theorem p2a (y z : Tr) : ¬ c1 (node y y) z := by
  intro h
  obtain ⟨Z, X, ea⟩ := c1_elim h
  have ⟨e1, e2⟩ := Tr.node.inj ea
  have e := e1.symm.trans e2
  have ⟨e3, _⟩ := Tr.node.inj e
  szc e3

theorem p2b (y z : Tr) : ¬ c2 (node y y) z := by
  intro h
  obtain ⟨W, X', x, Y, ea, eb⟩ := c2_elim h
  have ⟨e1, e2⟩ := Tr.node.inj ea
  rw [← e2] at eb
  have h1 := congrArg sz e1
  have h2 := congrArg sz eb
  simp only [sz] at h1 h2
  omega

/-! ### y*(x*x) cannot trigger R2 -/

theorem p4b (x y : Tr) : ¬ c2 y (node x x) := by
  intro h
  obtain ⟨W, X', x', Y, _, eb⟩ := c2_elim h
  have ⟨e1, e2⟩ := Tr.node.inj eb
  have e := e1.symm.trans e2
  have ⟨e3, _⟩ := Tr.node.inj e
  have ⟨e4, _⟩ := Tr.node.inj e3
  szc e4

/-! ### case A: y*(x*x) is free -/

theorem p5Aa (x y z : Tr) : ¬ c1 (node (node y y) z) (node y (node x x)) := by
  intro h
  obtain ⟨Z, X, ea⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj e1
  szc e2

theorem p5Ab (x y z : Tr) : ¬ c2 (node (node y y) z) (node y (node x x)) := by
  intro h
  obtain ⟨W, X', x', Y, ea, _⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj e1
  szc e2

/-! ### case B: y*(x*x) triggers R1, y = (((x*x)*(x*x))*Z')*((x*x)*(X'*X')), value X' -/

theorem p5Ba (x y z Z' X' : Tr)
    (ey : y = node (node (node (node x x) (node x x)) Z') (node (node x x) (node X' X'))) :
    ¬ c1 (node (node y y) z) X' := by
  intro h
  obtain ⟨Z, X, ea⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj e1
  have e := e2.symm.trans ey
  have ⟨_, e3⟩ := Tr.node.inj e
  szc e3

theorem p5Bb (x y z Z' X' : Tr)
    (ey : y = node (node (node (node x x) (node x x)) Z') (node (node x x) (node X' X'))) :
    ¬ c2 (node (node y y) z) X' := by
  intro h
  obtain ⟨W, X1, x', Y, ea, _⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj e1
  have e := e2.symm.trans ey
  have ⟨_, e3⟩ := Tr.node.inj e
  szc e3

theorem p6Ba (x y z Z' X' : Tr)
    (ey : y = node (node (node (node x x) (node x x)) Z') (node (node x x) (node X' X'))) :
    ¬ c1 (node (node (node y y) z) X') y := by
  intro h
  obtain ⟨Z, X, ea⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj ea
  have h1 := congrArg sz e2
  have h2 := congrArg sz ey
  simp only [sz] at h1 h2
  omega

theorem p6B (x y z Z' X' : Tr)
    (ey : y = node (node (node (node x x) (node x x)) Z') (node (node x x) (node X' X'))) :
    c2 (node (node (node y y) z) X') y := by
  subst ey
  exact c2_intro z X' x Z'

/-! ### the law -/

theorem law (x y z : Tr) : x = op (op (op (op y y) z) (op y (op x x))) y := by
  have e3 : op x x = node x x := op_free (by intro h; obtain ⟨Z, X, ea⟩ := c1_elim h; szc ea)
    (by intro h; obtain ⟨W, X', x', Y, ea, _⟩ := c2_elim h; szc ea)
  rw [op_free (p1a y) (p1b y), op_free (p2a y z) (p2b y z), e3]
  by_cases h1 : c1 y (node x x)
  · obtain ⟨Z', X', ey⟩ := c1_elim h1
    have e4 : op y (node x x) = X' := by
      rw [op_c1 h1]
      subst ey
      rfl
    rw [e4, op_free (p5Ba x y z Z' X' ey) (p5Bb x y z Z' X' ey),
      op_c2 (p6Ba x y z Z' X' ey) (p6B x y z Z' X' ey)]
    subst ey
    rfl
  · rw [op_free h1 (p4b x y), op_free (p5Aa x y z) (p5Ab x y z), op_c1 (c1_intro z x y)]
    rfl

/-- the statement in the shape of ALPS's `AustinGoal` for the artifact  x = (((y*y)*z)*(y*(x*x)))*y -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f (f (f y y) z) (f y (f x x))) y :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E6

#print axioms MDLab.TermModel.E6.law
#print axioms MDLab.TermModel.E6.austin
