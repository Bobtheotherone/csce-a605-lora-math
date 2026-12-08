import Mathlib

/-!
# Austin certificate E25964cond: `x = (y*((x*x)*y))*(z*z)`

Assembled by p8/austincert.py (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:46:40 (system clock).  Kind: model+conditional.
Class key (renaming, duality): `(x*((y*y)*x))*(z*z) = y`.
target_id: ETP 25964 (public; format demonstration of the conditional kind)
finite_source: none in this lab (format demonstration only; no external certificate is invoked)
model part: E25964_model_clause.lean  sha256 c4b0dbd5ee001bf4d37c9617229e20929ccc7b424ac33cff71e4f7cf3b0a683f  form alps  orientation law  producer: p8/austin_lean_a.py (premise-free clause); program => C(<y,<<x,x>,y>>,<z,z>,x) (law)
The statements below are written by the assembler before any part; the parts are checked through the bridges at the end.
-/

namespace AustinCert.E25964cond

/-- The law `x = (y*((x*x)*y))*(z*z)` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op (op y (op (op x x) y)) (op z z))

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf

end AustinCert.E25964cond

namespace AustinCert.E25964cond.ModelPart

/-
  Problem statement. GENERATED — do not edit, do not redefine in a submission.

    law:  x = (y ◇ ((x ◇ x) ◇ y)) ◇ (z ◇ z)

  Exactly one of `AustinGoal` and `TrivialGoal` is true, given the separately
  machine-checked fact that this law admits no nontrivial FINITE model.
-/
namespace Problem

/-- A magma satisfying the law. -/
def Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op (op y (op (op x x) y)) (op z z))

/-- There is a nontrivial model. (It is then necessarily infinite.) -/
def AustinGoal : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- Every model collapses. Equivalently `law ⊨ x = y`. -/
def TrivialGoal : Prop :=
  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b

end Problem

set_option linter.unusedVariables false

/-- Finite binary trees over countably many atoms: the carrier of every clause model. -/
inductive Tree where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq

namespace Tree

/-- Number of constructors.  A tree is never a proper subtree of itself: `v = t[v]` contradicts `size`. -/
def size : Tree → Nat
  | atom _ => 1
  | node a b => size a + size b + 1

def l : Tree → Tree
  | atom n => atom n
  | node a _ => a

def r : Tree → Tree
  | atom n => atom n
  | node _ b => b

theorem ite_hit {c : Prop} [Decidable c] (hc : c) {t e : Tree} : (if c then t else e) = t := by simp [hc]

theorem ite_miss {c : Prop} [Decidable c] (hc : ¬c) {t e : Tree} : (if c then t else e) = e := by simp [hc]

theorem atoms_ne : Tree.atom 0 ≠ Tree.atom 1 := by
  intro h
  have hs := congrArg (fun t => match t with | Tree.atom n => n | Tree.node _ _ => 0) h
  exact absurd hs (by decide)

end Tree

/-- The clause model: the exceptional product where (a, b) is an instance of the head, else the free pair. -/
def aop (a b : Tree) : Tree :=
  if a = (Tree.node (Tree.l a) (Tree.node (Tree.node (Tree.l (Tree.l (Tree.r a))) (Tree.l (Tree.l (Tree.r a)))) (Tree.l a))) ∧ b = (Tree.node (Tree.l b) (Tree.l b)) then (Tree.l (Tree.l (Tree.r a))) else Tree.node a b

theorem aop_hit (c0 c1 c2 : Tree) : aop (Tree.node c0 (Tree.node (Tree.node c1 c1) c0)) (Tree.node c2 c2) = c1 := by
  unfold aop; exact Tree.ite_hit ⟨rfl, rfl⟩

theorem aop_cases (a b : Tree) : aop a b = Tree.node a b ∨
    ∃ c0 c1 c2 : Tree, a = (Tree.node c0 (Tree.node (Tree.node c1 c1) c0)) ∧ b = (Tree.node c2 c2) ∧ aop a b = c1 := by
  by_cases h : a = (Tree.node (Tree.l a) (Tree.node (Tree.node (Tree.l (Tree.l (Tree.r a))) (Tree.l (Tree.l (Tree.r a)))) (Tree.l a))) ∧ b = (Tree.node (Tree.l b) (Tree.l b))
  · exact Or.inr ⟨(Tree.l a), (Tree.l (Tree.l (Tree.r a))), (Tree.l b), h.1, h.2, by unfold aop; exact Tree.ite_hit h⟩
  · exact Or.inl (by unfold aop; exact Tree.ite_miss h)

theorem aop_congr {a a' b b' : Tree} (ha : a = a') (hb : b = b') : aop a b = aop a' b' := by
  subst ha hb; rfl

theorem aop_law (v0 v1 v2 : Tree) : v0 = (aop (aop v1 (aop (aop v0 v0) v1)) (aop v2 v2)) := by
  rcases aop_cases v0 v0 with hf0 | ⟨k0_0, k0_1, k0_2, hA0, hB0, ho0⟩
  · have E0 := (aop_congr (Eq.refl v0) (Eq.refl v0)).trans hf0
    rcases aop_cases (Tree.node v0 v0) v1 with hf1 | ⟨k1_0, k1_1, k1_2, hA1, hB1, ho1⟩
    · have E1 := (aop_congr E0 (Eq.refl v1)).trans hf1
      rcases aop_cases v1 (Tree.node (Tree.node v0 v0) v1) with hf2 | ⟨k2_0, k2_1, k2_2, hA2, hB2, ho2⟩
      · have E2 := (aop_congr (Eq.refl v1) E1).trans hf2
        rcases aop_cases v2 v2 with hf3 | ⟨k3_0, k3_1, k3_2, hA3, hB3, ho3⟩
        · have E3 := (aop_congr (Eq.refl v2) (Eq.refl v2)).trans hf3
          have E4 := (aop_congr E2 E3).trans (aop_hit v1 v0 v2)
          exact E4.symm
        · skip
          subst hA3
          obtain ⟨q1a, q1b⟩ := Tree.node.inj hB3
          clear hB3
          subst q1a
          exact absurd (congrArg Tree.size q1b) (by simp only [Tree.size] <;> omega)
      · skip
        subst hA2
        obtain ⟨q2a, q2b⟩ := Tree.node.inj hB2
        clear hB2
        subst q2a
        obtain ⟨q3a, q3b⟩ := Tree.node.inj q2b
        clear q2b
        subst q3a
        exact absurd (congrArg Tree.size q3b) (by simp only [Tree.size] <;> omega)
    · skip
      obtain ⟨q4a, q4b⟩ := Tree.node.inj hA1
      clear hA1
      subst q4a
      exact absurd (congrArg Tree.size q4b) (by simp only [Tree.size] <;> omega)
  · skip
    subst hA0
    obtain ⟨q5a, q5b⟩ := Tree.node.inj hB0
    clear hB0
    subst q5a
    exact absurd (congrArg Tree.size q5b) (by simp only [Tree.size] <;> omega)

theorem solution : Problem.AustinGoal :=
  ⟨Tree, aop, ⟨Tree.atom 0, Tree.atom 1, Tree.atoms_ne⟩, fun x y z => aop_law x y z⟩

-- GENERATED. Forces `solution` to have exactly the type we asked for.
example : Problem.AustinGoal := solution

#print axioms solution

end AustinCert.E25964cond.ModelPart

theorem AustinCert.E25964cond.model_half : _root_.AustinCert.E25964cond.ModelHalf :=
  _root_.AustinCert.E25964cond.ModelPart.solution

theorem AustinCert.E25964cond.austin_of_finite_collapse (hfin : _root_.AustinCert.E25964cond.FiniteCollapseHalf) :
    _root_.AustinCert.E25964cond.Austin :=
  ⟨_root_.AustinCert.E25964cond.model_half, hfin⟩

#print axioms AustinCert.E25964cond.model_half
#print axioms AustinCert.E25964cond.austin_of_finite_collapse
