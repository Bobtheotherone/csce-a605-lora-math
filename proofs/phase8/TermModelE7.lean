/-!
# A term model for the artifact  x = (((((y*y)*z)*x)*y)*y)*y   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for one ledger artifact (course correction 2: David's trusted base).  The model is the set
of all binary trees over generators; the product is free except for one rule:
    ((((y*y)*z)*x)*y)*y  times  y   =   x.
No inner product of the law's right-hand side can trigger the rule (each would need a tree equal to one of its own
proper subtrees), so the outer product triggers it and returns x.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E7

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

/-- the left spine of depth five: `a = ((((y1*y2)*z)*x)*y3)*y4` -/
def spine : Tr → Option (Tr × Tr × Tr × Tr × Tr × Tr)
  | node (node (node (node (node y1 y2) z) x) y3) y4 => some (y1, y2, z, x, y3, y4)
  | _ => none

theorem spine_some {a y1 y2 z x y3 y4 : Tr} (h : spine a = some (y1, y2, z, x, y3, y4)) :
    a = node (node (node (node (node y1 y2) z) x) y3) y4 := by
  unfold spine at h
  split at h
  · simp at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    subst h1 h2 h3 h4 h5 h6
    rfl
  · simp at h

/-- the product -/
def op (a b : Tr) : Tr :=
  match spine a with
  | some (y1, y2, _, x, y3, y4) => if y1 = y2 ∧ y1 = y3 ∧ y1 = y4 ∧ y1 = b then x else node a b
  | none => node a b

theorem op_free (a b : Tr)
    (h : ∀ y1 y2 z x y3 y4, spine a = some (y1, y2, z, x, y3, y4) → ¬ (y1 = y2 ∧ y1 = y3 ∧ y1 = y4 ∧ y1 = b)) :
    op a b = node a b := by
  unfold op
  split
  · next y1 y2 z x y3 y4 hs => rw [if_neg (h y1 y2 z x y3 y4 hs)]
  · rfl

theorem s1 (y : Tr) : op y y = node y y := by
  apply op_free
  intro y1 y2 z x y3 y4 hs hc
  have e := congrArg sz (spine_some hs)
  have e1 : sz y1 = sz y := by rw [hc.2.2.2]
  simp only [sz] at e
  omega

theorem s2 (y z : Tr) : op (node y y) z = node (node y y) z := by
  apply op_free
  intro y1 y2 z' x y3 y4 hs hc
  have e := spine_some hs
  injection e with ea eb
  have e2 := congrArg sz ea
  have e1 : sz y1 = sz y := by rw [hc.2.2.1, ← eb]
  simp only [sz] at e2
  omega

theorem s3 (x y z : Tr) : op (node (node y y) z) x = node (node (node y y) z) x := by
  apply op_free
  intro y1 y2 z' x' y3 y4 hs hc
  have e := spine_some hs
  injection e with ea eb
  injection ea with ec ed
  have e2 := congrArg sz ec
  have e1 : sz y1 = sz y := by rw [hc.2.1, ← ed]
  simp only [sz] at e2
  omega

theorem s4 (x y z : Tr) : op (node (node (node y y) z) x) y = node (node (node (node y y) z) x) y := by
  apply op_free
  intro y1 y2 z' x' y3 y4 hs hc
  have e := spine_some hs
  injection e with ea eb
  injection ea with ec ed
  injection ec with ee ef
  have e2 := congrArg sz ee
  have e1 : sz y1 = sz y := by rw [hc.2.2.2]
  simp only [sz] at e2
  omega

theorem s5 (x y z : Tr) :
    op (node (node (node (node y y) z) x) y) y = node (node (node (node (node y y) z) x) y) y := by
  apply op_free
  intro y1 y2 z' x' y3 y4 hs hc
  have e := spine_some hs
  injection e with ea eb
  injection ea with ec ed
  injection ec with ee ef
  injection ee with eg eh
  have e2 := congrArg sz eg
  have e1 : sz y1 = sz y := by rw [hc.2.2.2]
  simp only [sz] at e2
  omega

theorem s6 (x y z : Tr) : op (node (node (node (node (node y y) z) x) y) y) y = x := by
  simp [op, spine]

/-- the law holds in the term model -/
theorem law (x y z : Tr) : x = op (op (op (op (op (op y y) z) x) y) y) y := by
  rw [s1, s2, s3, s4, s5, s6]

/-- the statement in the shape of ALPS's `AustinGoal` for the artifact  x = (((((y*y)*z)*x)*y)*y)*y -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f (f (f (f (f y y) z) x) y) y) y :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E7

#print axioms MDLab.TermModel.E7.law
#print axioms MDLab.TermModel.E7.austin
