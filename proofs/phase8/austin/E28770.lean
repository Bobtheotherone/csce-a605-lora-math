import Mathlib

/-!
# Austin certificate E28770: `x = (((y*y)*y)*x)*(y*z)`

Assembled by p8/austincert.py (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:45:04 (system clock).  Kind: full.
Class key (renaming, duality): `(((x*x)*x)*y)*(x*z) = y`.
target_id: ETP 28770 (public Austin law, KNOWN_AUSTIN_10; development only)
model part: E28770_model_clause.lean  sha256 995e83ed91bbd03ac50f03df9b3796a17db6d72d4a87e6ee6678eef571da2013  form alps  orientation law  producer: p8/austin_lean_b.py (clause with premises, depth 2); program S(y,z,h1) => C(<<<y,y>,y>,x>,h1,x) (law)
collapse part: E28770_collapse_fc.lean  sha256 81c869c5336305d1453ea35ed167fd1d879ee96f2dbd202d561a420e5deda263  form canonical  orientation law  producer: p8/austincert.py fc (G1)
The statements below are written by the assembler before any part; the parts are checked through the bridges at the end.
-/

namespace AustinCert.E28770

/-- The law `x = (((y*y)*y)*x)*(y*z)` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op (op (op (op y y) y) x) (op y z))

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf

end AustinCert.E28770

namespace AustinCert.E28770.ModelPart

namespace Problem

def Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op (op (op (op y y) y) x) (op y z))

def AustinGoal : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

def TrivialGoal : Prop :=
  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b

end Problem

/- law: x = (((y*y)*y)*x)*(y*z)   (clause model of the law) -/

/- Reusable prelude: finite binary trees and the operation of a functional relation. -/
inductive Tree : Type where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree

namespace Tree

def size : Tree → Nat
  | atom _ => 1
  | node l r => l.size + r.size + 1

theorem size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp only [size] <;> omega

theorem size_left_lt (l r : Tree) : l.size < (node l r).size := by
  simp only [size]; omega

theorem size_right_lt (l r : Tree) : r.size < (node l r).size := by
  simp only [size]; omega

theorem ne_node_left (l r : Tree) : l ≠ node l r := by
  intro h
  have e := congrArg size h
  simp only [size] at e
  omega

theorem ne_node_right (l r : Tree) : r ≠ node l r := by
  intro h
  have e := congrArg size h
  simp only [size] at e
  omega

theorem atom_ne : atom 0 ≠ atom 1 := by
  intro h
  injection h with h'
  exact absurd h' (by decide)

open Classical in
/-- The operation of a relation `R`: the chosen output where `R` fires, the free pair elsewhere. -/
noncomputable def opOf (R : Tree → Tree → Tree → Prop) (a b : Tree) : Tree :=
  if h : ∃ o, R a b o then Classical.choose h else node a b

set_option linter.deprecated false in
theorem opOf_cases (R : Tree → Tree → Tree → Prop) (a b : Tree) :
    opOf R a b = node a b ∨ R a b (opOf R a b) := by
  by_cases h : ∃ o, R a b o
  · right
    unfold opOf
    rw [dif_pos h]
    exact Classical.choose_spec h
  · left
    unfold opOf
    rw [dif_neg h]

set_option linter.deprecated false in
theorem opOf_of (R : Tree → Tree → Tree → Prop)
    (hfun : ∀ a b o o', R a b o → R a b o' → o = o') {a b o : Tree} (h : R a b o) :
    opOf R a b = o := by
  have hex : ∃ o, R a b o := ⟨o, h⟩
  unfold opOf
  rw [dif_pos hex]
  exact hfun a b _ _ (Classical.choose_spec hex) h

end Tree

namespace Tree

mutual
/-- `S a b o`: `o` is the free pair or an exceptional output of `a ◇ b`. -/
inductive S : Tree → Tree → Tree → Prop where
  | free (a b : Tree) : S a b (node a b)
  | exc {a b o : Tree} : C a b o → S a b o
/-- `C a b o`: the clause fires on `(a, b)` with output `o` (least fixed point). -/
inductive C : Tree → Tree → Tree → Prop where
  | mk {q0 q1 q2 q3 : Tree} : S q1 q2 q3 → C (node (node (node q1 q1) q1) q0) q3 q0
end

theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h

theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ q0 q1 q2 q3 : Tree, a = (node (node (node q1 q1) q1) q0) ∧ b = q3 ∧ o = q0 ∧ (q3 = node q1 q2 ∨ C q1 q2 q3) := by
  cases h with
  | mk s0 => exact ⟨_, _, _, _, rfl, rfl, rfl, S_inv s0⟩

/-- Functionality: two firings on the same inputs have the same output. -/
theorem C_fun (a b o o' : Tree) (h : C a b o) (h' : C a b o') : o = o' := by
  obtain ⟨u0, u1, u2, u3, ea, eb, eo, ha0⟩ := C_inv h
  obtain ⟨v0, v1, v2, v3, ea', eb', eo', hb0⟩ := C_inv h'
  (cases eo) <;> (cases eo') <;> (cases ea) <;> (cases eb) <;> (cases ea') <;> (cases eb')
    <;> (first | rfl | ((rcases ha0 with ha0 | ha0) <;> (first | (have hq : _ = _ := ha0; clear ha0; cases hq) | ((obtain ⟨t1001_0, t1001_1, t1001_2, t1001_3, ea1001, eb1001, eo1001, hp1001_0⟩ := C_inv ha0) <;> (cases ea1001) <;> (cases eb1001) <;> (cases eo1001) <;> (rcases hp1001_0 with hp1001_0 | hp1001_0) <;> (first | (have hq : _ = _ := hp1001_0; clear hp1001_0; cases hq) | ((obtain ⟨t1002_0, t1002_1, t1002_2, t1002_3, ea1002, eb1002, eo1002, hp1002_0⟩ := C_inv hp1001_0) <;> (cases ea1002) <;> (cases eb1002) <;> (cases eo1002) <;> (rcases hp1002_0 with hp1002_0 | hp1002_0) <;> (first | (have hq : _ = _ := hp1002_0; clear hp1002_0; cases hq) | (skip)))))) <;> (rcases hb0 with hb0 | hb0) <;> (first | (have hq : _ = _ := hb0; clear hb0; cases hq) | ((obtain ⟨t1003_0, t1003_1, t1003_2, t1003_3, ea1003, eb1003, eo1003, hp1003_0⟩ := C_inv hb0) <;> (cases ea1003) <;> (cases eb1003) <;> (cases eo1003) <;> (rcases hp1003_0 with hp1003_0 | hp1003_0) <;> (first | (have hq : _ = _ := hp1003_0; clear hp1003_0; cases hq) | ((obtain ⟨t1004_0, t1004_1, t1004_2, t1004_3, ea1004, eb1004, eo1004, hp1004_0⟩ := C_inv hp1003_0) <;> (cases ea1004) <;> (cases eb1004) <;> (cases eo1004) <;> (rcases hp1004_0 with hp1004_0 | hp1004_0) <;> (first | (have hq : _ = _ := hp1004_0; clear hp1004_0; cases hq) | (skip)))))) <;> rfl))

/-- The magma operation of the clause model. -/
noncomputable def op (a b : Tree) : Tree := opOf C a b

theorem op_cases (a b : Tree) : op a b = node a b ∨ C a b (op a b) := opOf_cases C a b

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := opOf_of C C_fun h

theorem law (a0 a1 a2 : Tree) : op (op (op (op a1 a1) a1) a0) (op a1 a2) = a0 := by
  have c1 := op_cases a1 a1
  generalize op a1 a1 = w1 at c1 ⊢
  have c2 := op_cases w1 a1
  generalize op w1 a1 = w2 at c2 ⊢
  have c3 := op_cases w2 a0
  generalize op w2 a0 = w3 at c3 ⊢
  have c4 := op_cases a1 a2
  generalize op a1 a2 = w4 at c4 ⊢
  (rcases c1 with c1 | c1) <;> (first | (subst c1) | ((obtain ⟨t1_0, t1_1, t1_2, t1_3, ea1, eb1, eo1, hp1_0⟩ := C_inv c1) <;> (cases ea1) <;> (cases eb1) <;> (cases eo1) <;> (rcases hp1_0 with hp1_0 | hp1_0) <;> (first | (have hq : _ = _ := hp1_0; clear hp1_0; cases hq) | ((obtain ⟨t2_0, t2_1, t2_2, t2_3, ea2, eb2, eo2, hp2_0⟩ := C_inv hp1_0) <;> (cases ea2) <;> (cases eb2) <;> (cases eo2) <;> (rcases hp2_0 with hp2_0 | hp2_0) <;> (first | (have hq : _ = _ := hp2_0; clear hp2_0; cases hq) | ((obtain ⟨t3_0, t3_1, t3_2, t3_3, ea3, eb3, eo3, hp3_0⟩ := C_inv hp2_0) <;> (cases ea3) <;> (cases eb3) <;> (cases eo3) <;> (rcases hp3_0 with hp3_0 | hp3_0) <;> (first | (have hq : _ = _ := hp3_0; clear hp3_0; cases hq) | (skip))))))))
    <;> (rcases c2 with c2 | c2) <;> (first | (subst c2) | ((obtain ⟨t4_0, t4_1, t4_2, t4_3, ea4, eb4, eo4, hp4_0⟩ := C_inv c2) <;> (cases ea4) <;> (cases eb4) <;> (cases eo4) <;> (rcases hp4_0 with hp4_0 | hp4_0) <;> (first | (have hq : _ = _ := hp4_0; clear hp4_0; cases hq) | ((obtain ⟨t5_0, t5_1, t5_2, t5_3, ea5, eb5, eo5, hp5_0⟩ := C_inv hp4_0) <;> (cases ea5) <;> (cases eb5) <;> (cases eo5) <;> (rcases hp5_0 with hp5_0 | hp5_0) <;> (first | (have hq : _ = _ := hp5_0; clear hp5_0; cases hq) | ((obtain ⟨t6_0, t6_1, t6_2, t6_3, ea6, eb6, eo6, hp6_0⟩ := C_inv hp5_0) <;> (cases ea6) <;> (cases eb6) <;> (cases eo6) <;> (rcases hp6_0 with hp6_0 | hp6_0) <;> (first | (have hq : _ = _ := hp6_0; clear hp6_0; cases hq) | (skip))))))))
    <;> (rcases c3 with c3 | c3) <;> (first | (subst c3) | ((obtain ⟨t7_0, t7_1, t7_2, t7_3, ea7, eb7, eo7, hp7_0⟩ := C_inv c3) <;> (cases ea7) <;> (cases eb7) <;> (cases eo7) <;> (rcases hp7_0 with hp7_0 | hp7_0) <;> (first | (have hq : _ = _ := hp7_0; clear hp7_0; cases hq) | ((obtain ⟨t8_0, t8_1, t8_2, t8_3, ea8, eb8, eo8, hp8_0⟩ := C_inv hp7_0) <;> (cases ea8) <;> (cases eb8) <;> (cases eo8) <;> (rcases hp8_0 with hp8_0 | hp8_0) <;> (first | (have hq : _ = _ := hp8_0; clear hp8_0; cases hq) | ((obtain ⟨t9_0, t9_1, t9_2, t9_3, ea9, eb9, eo9, hp9_0⟩ := C_inv hp8_0) <;> (cases ea9) <;> (cases eb9) <;> (cases eo9) <;> (rcases hp9_0 with hp9_0 | hp9_0) <;> (first | (have hq : _ = _ := hp9_0; clear hp9_0; cases hq) | (skip))))))))
    <;> (rcases c4 with c4 | c4) <;> (first | (subst c4) | ((obtain ⟨t10_0, t10_1, t10_2, t10_3, ea10, eb10, eo10, hp10_0⟩ := C_inv c4) <;> (cases ea10) <;> (cases eb10) <;> (cases eo10) <;> (rcases hp10_0 with hp10_0 | hp10_0) <;> (first | (have hq : _ = _ := hp10_0; clear hp10_0; cases hq) | ((obtain ⟨t11_0, t11_1, t11_2, t11_3, ea11, eb11, eo11, hp11_0⟩ := C_inv hp10_0) <;> (cases ea11) <;> (cases eb11) <;> (cases eo11) <;> (rcases hp11_0 with hp11_0 | hp11_0) <;> (first | (have hq : _ = _ := hp11_0; clear hp11_0; cases hq) | ((obtain ⟨t12_0, t12_1, t12_2, t12_3, ea12, eb12, eo12, hp12_0⟩ := C_inv hp11_0) <;> (cases ea12) <;> (cases eb12) <;> (cases eo12) <;> (rcases hp12_0 with hp12_0 | hp12_0) <;> (first | (have hq : _ = _ := hp12_0; clear hp12_0; cases hq) | (skip))))))))
    <;> (apply op_of_C; apply C.mk) <;> (first | (exact S.free _ _) | (apply S.exc; assumption))

end Tree

theorem solution : Problem.AustinGoal :=
  ⟨Tree, Tree.op, ⟨Tree.atom 0, Tree.atom 1, Tree.atom_ne⟩,
   fun x y z => (Tree.law x y z).symm⟩

example : Problem.AustinGoal := solution

#print axioms solution

end AustinCert.E28770.ModelPart

namespace AustinCert.E28770.CollapsePart

/-!
Finite-collapse part for `x = (((y*y)*y)*x)*(y*z)`, written by p8/austincert.py fc (austincert v1 (G1, 2026-11-20)) at 2026-11-20 12:42:45.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "nodes": 11594, "merges": 11583, "passes": 2, "seconds": 0.17}; 85 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) y) x) (op y z))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 p1 s t : M), op s (op p0 p1) = op t (op p0 p1) → s = t := by
    intro p0 p1
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p1))).mpr (fun q => ⟨_, (h q p0 p1).symm⟩)
  have e484 : b = (op (op (op (op a a) a) b) (op a a)) := h b a a
  have e2420 : (op b b) = (op (op (op (op a a) a) (op b b)) (op a a)) := h (op b b) a a
  have e6315 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b b)) := h (op b (op b b)) b b
  have e10648 : b = (op (op (op b b) b) (op b (op b b))) := hinjR (op (op (op a a) a) (op b b)) (op a a) _ _ ((congrArg (op b) e2420.symm).trans (e6315.trans (congrArg (op (op (op (op b b) b) (op b (op b b)))) e2420)))
  have e1927 : (op a b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op b (op b b)))) := h (op a b) (op (op b b) b) (op b (op b b))
  have e11348 : a = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op a) e484.symm).trans (e1927.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b))) (e10648.symm.trans e484))))
  have e10635 : (op (op b b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op b b) b) (op (op b b) b) (op a (op b b))
  have e10639 : (op (op b b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op b b) b) (op (op b b) b) (op b (op b b))
  have e10980 : (op b b) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op b b)) e484.symm).trans (e10639.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b))) (e10648.symm.trans e484))))
  have e4379 : (op a (op b b)) = (op (op (op (op b b) b) (op a (op b b))) (op b b)) := h (op a (op b b)) b b
  have e10824 : a = (op (op (op b b) b) (op a (op b b))) := hinjR (op (op (op a a) a) (op b b)) (op a a) _ _ ((congrArg (op a) e2420.symm).trans (e4379.trans (congrArg (op (op (op (op b b) b) (op a (op b b)))) e2420)))
  have e10981 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op b b) a) := congr (congrArg op e10980.symm) e10824.symm
  have e11014 : (op (op (op b b) b) (op (op b b) b)) = (op (op (op b b) a) (op (op b b) a)) := congr (congrArg op (e10635.trans e10981)) (e10635.trans e10981)
  have e10998 : (op (op (op b b) b) (op (op b b) a)) = (op (op (op b b) a) (op (op b b) a)) := congrArg (fun t => op t (op (op b b) a)) (e10635.trans e10981)
  have e10515 : (op (op b b) b) = (op (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) (op (op (op a a) b) (op (op b b) b))) := h (op (op b b) b) (op (op a a) b) (op (op b b) b)
  have e7731 : (op (op a a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op a a) b) (op (op b b) b) (op a (op b b))
  have e7735 : (op (op a a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op a a) b) (op (op b b) b) (op b (op b b))
  have e11184 : (op a a) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op a a)) e484.symm).trans (e7735.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b))) (e10648.symm.trans e484))))
  have e11185 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op a a) a) := congr (congrArg op e11184.symm) e10824.symm
  have e11216 : (op (op (op a a) b) (op (op a a) b)) = (op (op (op a a) a) (op (op a a) a)) := congr (congrArg op (e7731.trans e11185)) (e7731.trans e11185)
  have e11217 : (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) = (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) := congr (congrArg op e11216) (e7731.trans e11185)
  have e11218 : (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) a)) := congr (congrArg op e11217) (e10635.trans e10981)
  have e10989 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) a)) := congrArg (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a))) (e10635.trans e10981)
  have e0 : a = (op (op (op (op a a) a) a) (op a a)) := h a a a
  have e1452 : (op a b) = (op (op (op (op a a) a) (op a b)) (op a a)) := h (op a b) a a
  have e3389 : (op a (op a b)) = (op (op (op (op a a) a) (op a (op a b))) (op a b)) := h (op a (op a b)) a b
  have e10904 : a = (op (op (op a a) a) (op a (op a b))) := hinjR (op (op (op a a) a) (op a b)) (op a a) _ _ ((congrArg (op a) e1452.symm).trans (e3389.trans (congrArg (op (op (op (op a a) a) (op a (op a b)))) e1452)))
  have e10908 : (op (op (op (op a a) a) (op a (op a b))) (op a a)) = (op a (op a a)) := congrArg (fun t => op t (op a a)) e10904.symm
  have e3388 : (op a (op a b)) = (op (op (op (op a a) a) (op a (op a b))) (op a a)) := h (op a (op a b)) a a
  have e10933 : (op (op (op a a) a) (op a (op a a))) = (op (op (op a a) a) (op a (op a b))) := congrArg (op (op (op a a) a)) (e10908.symm.trans e3388.symm)
  have e10478 : (op (op b b) b) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) (op (op (op a a) a) (op a (op a a)))) := h (op (op b b) b) (op (op a a) a) (op a (op a a))
  have e11051 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b)) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) := hinjR (op (op (op a a) a) a) (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b b) b))) ((e0.symm.trans e10904).trans e10933.symm)).trans ((e10478.symm.trans e10635).trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b))) (e10824.symm.trans e0))))
  have e2891 : (op b b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op a (op b b)))) := h (op b b) (op (op b b) b) (op a (op b b))
  have e2895 : (op b b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op b (op b b)))) := h (op b b) (op (op b b) b) (op b (op b b))
  have e11248 : b = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op b) e484.symm).trans (e2895.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b))) (e10648.symm.trans e484))))
  have e11249 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) (op (op (op b b) b) (op a (op b b)))) = (op b a) := congr (congrArg op e11248.symm) e10824.symm
  have e9671 : (op (op b a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op b a) b) (op (op b b) b) (op b (op b b))
  have e11052 : (op b a) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op b a)) e484.symm).trans (e9671.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b))) (e10648.symm.trans e484))))
  have e9510 : (op (op b a) b) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) (op (op (op a a) a) (op a (op a a)))) := h (op (op b a) b) (op (op a a) a) (op a (op a a))
  have e9667 : (op (op b a) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op b a) b) (op (op b b) b) (op a (op b b))
  have e11119 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) := hinjR (op (op (op a a) a) a) (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b))) ((e0.symm.trans e10904).trans e10933.symm)).trans ((e9510.symm.trans e9667).trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b))) (e10824.symm.trans e0))))
  have e11053 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b a) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op b a) a) := congr (congrArg op e11052.symm) e10824.symm
  have e11060 : (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) b)) = (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) := congrArg (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a))) (e9667.trans e11053)
  have e11202 : (op (op (op a a) b) (op (op b b) b)) = (op (op (op a a) a) (op (op b b) a)) := congr (congrArg op (e7731.trans e11185)) (e10635.trans e10981)
  have e11250 : (op (op (op (op (op (op a a) b) (op (op a a) b)) (op (op a a) b)) (op (op b b) b)) (op (op (op a a) b) (op (op b b) b))) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) (op (op (op a a) a) (op (op b b) a))) := congr (congrArg op ((((((((e11218.trans e10989.symm).trans e11051).trans e10980.symm).trans e2891).trans e11249).trans e11052).trans e11119.symm).trans e11060)) e11202
  have e9040 : (op (op b a) a) = (op (op (op (op (op (op a a) a) (op (op a a) a)) (op (op a a) a)) (op (op b a) a)) (op (op (op a a) a) (op (op b b) a))) := h (op (op b a) a) (op (op a a) a) (op (op b b) a)
  have e11261 : (op (op (op b b) b) (op (op b b) a)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op ((e10515.trans e11250).trans e9040.symm)) ((((e10981.symm.trans e10635.symm).trans e10515).trans e11250).trans e9040.symm)
  have e11262 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op ((e11014.trans e10998.symm).trans e11261)) ((e10515.trans e11250).trans e9040.symm)
  have e8703 : (op (op a b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op b (op b b)))) := h (op (op a b) b) (op (op b b) b) (op b (op b b))
  have e11120 : (op a b) = (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) := hinjR (op (op (op a a) a) b) (op a a) _ _ ((congrArg (op (op a b)) e484.symm).trans (e8703.trans (congrArg (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b))) (e10648.symm.trans e484))))
  have e8667 : (op (op a b) b) = (op (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) (op (op (op b a) b) (op (op b b) b))) := h (op (op a b) b) (op (op b a) b) (op (op b b) b)
  have e11086 : (op (op (op b a) b) (op (op b a) b)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op (e9667.trans e11053)) (e9667.trans e11053)
  have e11087 : (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) = (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11086) (e9667.trans e11053)
  have e8699 : (op (op a b) b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op a (op b b)))) := h (op (op a b) b) (op (op b b) b) (op a (op b b))
  have e11121 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) (op (op (op b b) b) (op a (op b b)))) = (op (op a b) a) := congr (congrArg op e11120.symm) e10824.symm
  have e11123 : (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op a b) a)) := congr (congrArg op e11087) (e8699.trans e11121)
  have e11264 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op a b) a)) := congr (congrArg op e11262) (e8699.trans e11121)
  have e1923 : (op a b) = (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op a (op b b)))) := h (op a b) (op (op b b) b) (op a (op b b))
  have e11349 : (op (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) (op (op (op b b) b) (op a (op b b)))) = (op a a) := congr (congrArg op e11348.symm) e10824.symm
  have e11015 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) := congr (congrArg op e11014) (e10635.trans e10981)
  have e11186 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a a) b)) = (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) := congr (congrArg op e11015) (e7731.trans e11185)
  have e11288 : (op (op (op b a) b) (op (op b b) b)) = (op (op (op b a) a) (op (op b a) a)) := congr (congrArg op (e9667.trans e11053)) ((e10515.trans e11250).trans e9040.symm)
  have e11350 : (op (op (op (op (op (op b a) b) (op (op b a) b)) (op (op b a) b)) (op (op a b) b)) (op (op (op b a) b) (op (op b b) b))) = (op (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) (op (op (op b b) a) (op (op b b) a))) := congr (congrArg op ((((((e11123.trans e11264.symm).trans e11120.symm).trans e1923).trans e11349).trans e11184).trans e11186)) ((e11288.trans e11261.symm).trans e10998)
  have e7236 : (op (op a a) a) = (op (op (op (op (op (op b b) a) (op (op b b) a)) (op (op b b) a)) (op (op a a) a)) (op (op (op b b) a) (op (op b b) a))) := h (op (op a a) a) (op (op b b) a) (op (op b b) a)
  have e5325 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a b)) := h (op b (op a b)) a b
  have e10738 : b = (op (op (op a a) a) (op b (op a b))) := hinjR (op (op (op a a) a) (op a b)) (op a a) _ _ ((congrArg (op b) e1452.symm).trans (e5325.trans (congrArg (op (op (op (op a a) a) (op b (op a b)))) e1452)))
  have e10739 : (op (op (op (op a a) a) (op b (op a b))) (op a (op b b))) = (op b (op a (op b b))) := congrArg (fun t => op t (op a (op b b))) e10738.symm
  have e5329 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a (op b b))) := h (op b (op a b)) a (op b b)
  have e5324 : (op b (op a b)) = (op (op (op (op a a) a) (op b (op a b))) (op a a)) := h (op b (op a b)) a a
  have e10743 : (op (op (op (op a a) a) (op b (op a b))) (op a a)) = (op b (op a a)) := congrArg (fun t => op t (op a a)) e10738.symm
  have e10770 : (op (op (op a a) a) (op b (op a a))) = (op (op (op a a) a) (op b (op a b))) := congrArg (op (op (op a a) a)) (e10743.symm.trans e5324.symm)
  have e515 : b = (op (op (op (op b b) b) b) (op b (op a (op b b)))) := h b b (op a (op b b))
  have e11504 : (op (op a a) a) = (op (op (op b b) b) b) := hinjR b (op a a) _ _ ((congrArg (op (op (op a a) a)) (Eq.refl (op b (op a a)))).trans (((e10770.trans e10738.symm).trans e515).trans (congrArg (op (op (op (op b b) b) b)) (((e10739.symm.trans e5329.symm).trans e5324).trans e10743))))
  have e5808 : (op b (op b a)) = (op (op (op (op a a) a) (op b (op b a))) (op a a)) := h (op b (op b a)) a a
  have e10649 : (op (op (op (op b b) b) (op b (op b b))) (op b (op b b))) = (op b (op b (op b b))) := congrArg (fun t => op t (op b (op b b))) e10648.symm
  have e6319 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b (op b b))) := h (op b (op b b)) b (op b b)
  have e6314 : (op b (op b b)) = (op (op (op (op b b) b) (op b (op b b))) (op b a)) := h (op b (op b b)) b a
  have e10653 : (op (op (op (op b b) b) (op b (op b b))) (op b a)) = (op b (op b a)) := congrArg (fun t => op t (op b a)) e10648.symm
  have e10674 : (op (op (op b b) b) (op b (op b a))) = (op (op (op b b) b) (op b (op b b))) := congrArg (op (op (op b b) b)) (e10653.symm.trans e6314.symm)
  have e519 : b = (op (op (op (op b b) b) b) (op b (op b (op b b)))) := h b b (op b (op b b))
  have e11433 : (op (op b b) b) = (op (op (op b b) b) b) := hinjR (op (op (op a a) a) (op b (op b a))) (op a a) _ _ ((congrArg (op (op (op b b) b)) e5808.symm).trans (((e10674.trans e10648.symm).trans e519).trans (congrArg (op (op (op (op b b) b) b)) ((((e10649.symm.trans e6319.symm).trans e6314).trans e10653).trans e5808))))
  have e11505 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op a b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11262) (((((((e8667.trans e11350).trans e7236.symm).trans e11504).trans e11433.symm).trans e10515).trans e11250).trans e9040.symm)
  have e11263 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op (op b b) b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op (op b a) a)) := congr (congrArg op e11262) ((e10515.trans e11250).trans e9040.symm)
  have e11532 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op a b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op b a)) := congr (congrArg op e11262) (((((e11120.trans e11505).trans e11263.symm).trans e10980.symm).trans e2891).trans e11249)
  have e11270 : (op (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) b)) (op b b)) = (op (op (op (op (op b a) a) (op (op b a) a)) (op (op b a) a)) (op b a)) := congr (congrArg op e11262) (e2891.trans e11249)
  exact (((e11348.trans e11532).trans e11270.symm).trans e11248.symm)

end AustinCert.E28770.CollapsePart

theorem AustinCert.E28770.model_half : _root_.AustinCert.E28770.ModelHalf :=
  _root_.AustinCert.E28770.ModelPart.solution

theorem AustinCert.E28770.finite_collapse_half : _root_.AustinCert.E28770.FiniteCollapseHalf :=
  fun M inst op h => @_root_.AustinCert.E28770.CollapsePart.finite_collapse M inst op h

theorem AustinCert.E28770.austin : _root_.AustinCert.E28770.Austin :=
  ⟨_root_.AustinCert.E28770.model_half, _root_.AustinCert.E28770.finite_collapse_half⟩

#print axioms AustinCert.E28770.austin
#print axioms AustinCert.E28770.model_half
