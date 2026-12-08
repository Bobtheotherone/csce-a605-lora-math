import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Austin certificate H0165: `x = y*((z*y)*(x*(x*(y*y))))`

Assembled by p8/austincert.py (austincert v1.1 (G1, 2026-11-20)) at 2026-11-20 13:35:29 (system clock).  Kind: full.
Class key (renaming, duality): `((((x*x)*y)*y)*(x*z))*x = y`.
target_id: H0165
note: ALPS hard tier; both halves kernel-checked
model part: H0165_model_clause.lean  sha256 00fada9a70342ee338a01133fe5dc3a7068db5238f4c3b05ff0c075636162e24  form alps  orientation law  producer: p8/austin_lean_b.py (clause with premises, depth 1); program S(z,y,h1) => C(y,<h1,<x,<x,<y,y>>>>,x) (law)
collapse part: H0165_collapse_fc.lean  sha256 33d0e0578203329b59cfbe7e8cdaaabbc42e3c0ffd3a0c7a9988e32c9a917581  form canonical  orientation law  producer: p8/austincert.py fc v1 (G1)
The statements below are written by the assembler before any part; the parts are checked through the bridges at the end.
-/

namespace AustinCert.H0165

/-- The law `x = y*((z*y)*(x*(x*(y*y))))` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op y (op (op z y) (op x (op x (op y y)))))

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf

end AustinCert.H0165

namespace AustinCert.H0165.ModelPart

namespace Problem

def Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op y (op (op z y) (op x (op x (op y y)))))

def AustinGoal : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

def TrivialGoal : Prop :=
  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b

end Problem

/- law: x = y*((z*y)*(x*(x*(y*y))))   (clause model of the law) -/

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
  | mk {q0 q1 q2 q3 : Tree} : S q2 q1 q3 → C q1 (node q3 (node q0 (node q0 (node q1 q1)))) q0
end

theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h

theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ q0 q1 q2 q3 : Tree, a = q1 ∧ b = (node q3 (node q0 (node q0 (node q1 q1)))) ∧ o = q0 ∧ (q3 = node q2 q1 ∨ C q2 q1 q3) := by
  cases h with
  | mk s0 => exact ⟨_, _, _, _, rfl, rfl, rfl, S_inv s0⟩

/-- Functionality: two firings on the same inputs have the same output. -/
theorem C_fun (a b o o' : Tree) (h : C a b o) (h' : C a b o') : o = o' := by
  obtain ⟨u0, u1, u2, u3, ea, eb, eo, ha0⟩ := C_inv h
  obtain ⟨v0, v1, v2, v3, ea', eb', eo', hb0⟩ := C_inv h'
  (cases eo) <;> (cases eo') <;> (cases ea) <;> (cases eb) <;> (cases ea') <;> (cases eb')
    <;> (first | rfl | ((rcases ha0 with ha0 | ha0) <;> (first | (have hq : _ = _ := ha0; clear ha0; cases hq) | ((obtain ⟨t1001_0, t1001_1, t1001_2, t1001_3, ea1001, eb1001, eo1001, hp1001_0⟩ := C_inv ha0) <;> (cases ea1001) <;> (cases eb1001) <;> (cases eo1001) <;> (rcases hp1001_0 with hp1001_0 | hp1001_0) <;> (first | (have hq : _ = _ := hp1001_0; clear hp1001_0; cases hq) | (skip)))) <;> (rcases hb0 with hb0 | hb0) <;> (first | (have hq : _ = _ := hb0; clear hb0; cases hq) | ((obtain ⟨t1002_0, t1002_1, t1002_2, t1002_3, ea1002, eb1002, eo1002, hp1002_0⟩ := C_inv hb0) <;> (cases ea1002) <;> (cases eb1002) <;> (cases eo1002) <;> (rcases hp1002_0 with hp1002_0 | hp1002_0) <;> (first | (have hq : _ = _ := hp1002_0; clear hp1002_0; cases hq) | (skip)))) <;> rfl))

/-- The magma operation of the clause model. -/
noncomputable def op (a b : Tree) : Tree := opOf C a b

theorem op_cases (a b : Tree) : op a b = node a b ∨ C a b (op a b) := opOf_cases C a b

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := opOf_of C C_fun h

theorem law (a0 a1 a2 : Tree) : op a1 (op (op a2 a1) (op a0 (op a0 (op a1 a1)))) = a0 := by
  have c1 := op_cases a2 a1
  generalize op a2 a1 = w1 at c1 ⊢
  have c2 := op_cases a1 a1
  generalize op a1 a1 = w2 at c2 ⊢
  have c3 := op_cases a0 w2
  generalize op a0 w2 = w3 at c3 ⊢
  have c4 := op_cases a0 w3
  generalize op a0 w3 = w4 at c4 ⊢
  have c5 := op_cases w1 w4
  generalize op w1 w4 = w5 at c5 ⊢
  (rcases c1 with c1 | c1) <;> (first | (subst c1) | ((obtain ⟨t1_0, t1_1, t1_2, t1_3, ea1, eb1, eo1, hp1_0⟩ := C_inv c1) <;> (cases ea1) <;> (cases eb1) <;> (cases eo1) <;> (rcases hp1_0 with hp1_0 | hp1_0) <;> (first | (have hq : _ = _ := hp1_0; clear hp1_0; cases hq) | ((obtain ⟨t2_0, t2_1, t2_2, t2_3, ea2, eb2, eo2, hp2_0⟩ := C_inv hp1_0) <;> (cases ea2) <;> (cases eb2) <;> (cases eo2) <;> (rcases hp2_0 with hp2_0 | hp2_0) <;> (first | (have hq : _ = _ := hp2_0; clear hp2_0; cases hq) | (skip))))))
    <;> (rcases c2 with c2 | c2) <;> (first | (subst c2) | ((obtain ⟨t3_0, t3_1, t3_2, t3_3, ea3, eb3, eo3, hp3_0⟩ := C_inv c2) <;> (cases ea3) <;> (cases eb3) <;> (cases eo3) <;> (rcases hp3_0 with hp3_0 | hp3_0) <;> (first | (have hq : _ = _ := hp3_0; clear hp3_0; cases hq) | ((obtain ⟨t4_0, t4_1, t4_2, t4_3, ea4, eb4, eo4, hp4_0⟩ := C_inv hp3_0) <;> (cases ea4) <;> (cases eb4) <;> (cases eo4) <;> (rcases hp4_0 with hp4_0 | hp4_0) <;> (first | (have hq : _ = _ := hp4_0; clear hp4_0; cases hq) | (skip))))))
    <;> (rcases c3 with c3 | c3) <;> (first | (subst c3) | ((obtain ⟨t5_0, t5_1, t5_2, t5_3, ea5, eb5, eo5, hp5_0⟩ := C_inv c3) <;> (cases ea5) <;> (cases eb5) <;> (cases eo5) <;> (rcases hp5_0 with hp5_0 | hp5_0) <;> (first | (have hq : _ = _ := hp5_0; clear hp5_0; cases hq) | ((obtain ⟨t6_0, t6_1, t6_2, t6_3, ea6, eb6, eo6, hp6_0⟩ := C_inv hp5_0) <;> (cases ea6) <;> (cases eb6) <;> (cases eo6) <;> (rcases hp6_0 with hp6_0 | hp6_0) <;> (first | (have hq : _ = _ := hp6_0; clear hp6_0; cases hq) | (skip))))))
    <;> (rcases c4 with c4 | c4) <;> (first | (subst c4) | ((obtain ⟨t7_0, t7_1, t7_2, t7_3, ea7, eb7, eo7, hp7_0⟩ := C_inv c4) <;> (cases ea7) <;> (cases eb7) <;> (cases eo7) <;> (rcases hp7_0 with hp7_0 | hp7_0) <;> (first | (have hq : _ = _ := hp7_0; clear hp7_0; cases hq) | ((obtain ⟨t8_0, t8_1, t8_2, t8_3, ea8, eb8, eo8, hp8_0⟩ := C_inv hp7_0) <;> (cases ea8) <;> (cases eb8) <;> (cases eo8) <;> (rcases hp8_0 with hp8_0 | hp8_0) <;> (first | (have hq : _ = _ := hp8_0; clear hp8_0; cases hq) | (skip))))))
    <;> (rcases c5 with c5 | c5) <;> (first | (subst c5) | ((obtain ⟨t9_0, t9_1, t9_2, t9_3, ea9, eb9, eo9, hp9_0⟩ := C_inv c5) <;> (cases ea9) <;> (cases eb9) <;> (cases eo9) <;> (rcases hp9_0 with hp9_0 | hp9_0) <;> (first | (have hq : _ = _ := hp9_0; clear hp9_0; cases hq) | ((obtain ⟨t10_0, t10_1, t10_2, t10_3, ea10, eb10, eo10, hp10_0⟩ := C_inv hp9_0) <;> (cases ea10) <;> (cases eb10) <;> (cases eo10) <;> (rcases hp10_0 with hp10_0 | hp10_0) <;> (first | (have hq : _ = _ := hp10_0; clear hp10_0; cases hq) | (skip))))))
    <;> (apply op_of_C; apply C.mk) <;> (first | (exact S.free _ _) | (apply S.exc; assumption))

end Tree

theorem solution : Problem.AustinGoal :=
  ⟨Tree, Tree.op, ⟨Tree.atom 0, Tree.atom 1, Tree.atom_ne⟩,
   fun x y z => (Tree.law x y z).symm⟩

example : Problem.AustinGoal := solution

#print axioms solution

end AustinCert.H0165.ModelPart

namespace AustinCert.H0165.CollapsePart

/-!
Finite-collapse part for `x = y*((z*y)*(x*(x*(y*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:54.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22698, "merges": 22697, "passes": 3, "seconds": 0.69}; 222 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op z y) (op x (op x (op y y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e155 : a = (op (op a (op a b)) (op (op b (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) := h a (op a (op a b)) b
  have e3587 : (op a (op a b)) = (op (op a (op b b)) (op (op b (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op a (op a b)) (op a (op b b)) b
  have e4731 : (op a (op b b)) = (op (op (op a b) b) (op (op b (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) := h (op a (op b b)) (op (op a b) b) b
  have e8251 : (op (op a b) b) = (op b (op (op b b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) := h (op (op a b) b) b b
  have e10283 : (op (op b b) b) = (op (op b b) (op (op (op a (op b b)) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) := h (op (op b b) b) (op b b) (op a (op b b))
  have e10996 : b = (op (op (op a (op b b)) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10283.trans (congrArg (fun t => op t (op (op (op a (op b b)) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e682 : b = (op (op a (op b b)) (op (op a (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) := h b (op a (op b b)) a
  have e683 : b = (op (op a (op b b)) (op (op b (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) := h b (op a (op b b)) b
  have e20188 : (op (op a (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b)))))) = (op (op b (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e682.symm.trans e683).trans (congrArg (fun t => op t (op (op b (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e10274 : (op (op b b) b) = (op (op b b) (op (op a (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) := h (op (op b b) b) (op b b) a
  have e11005 : b = (op (op a (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10274.trans (congrArg (fun t => op t (op (op a (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e20837 : (op (op a (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b)))))) = (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e682.symm.trans e11005).trans (congrArg (fun t => op t (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) (Eq.refl (op a (op b b))))))
  have e2486 : (op b b) = (op (op a b) (op (op a (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) := h (op b b) (op a b) a
  have e2487 : (op b b) = (op (op a b) (op (op b (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) := h (op b b) (op a b) b
  have e18454 : (op (op a (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b))))) = (op (op b (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) (Eq.refl (op a b))).trans ((e2486.symm.trans e2487).trans (congrArg (fun t => op t (op (op b (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) (Eq.refl (op a b)))))
  have e6314 : (op b (op b b)) = (op b (op (op a b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b a
  have e14793 : (op b b) = (op (op a b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6314.trans (congrArg (fun t => op t (op (op a b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20857 : (op (op a (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b))))) = (op (op b (op b b)) (op (op b (op b b)) (op b b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) (Eq.refl (op a b))).trans ((e2486.symm.trans e14793).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op b b)))) (Eq.refl (op a b)))))
  have e2530 : (op b b) = (op (op b b) (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) a
  have e6315 : (op b (op b b)) = (op b (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b b
  have e14792 : (op b b) = (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6315.trans (congrArg (fun t => op t (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20856 : (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op b (op b b)) (op (op b (op b b)) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e2530.symm.trans e14792).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e2543 : (op b b) = (op (op b b) (op (op (op b (op b b)) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b (op b b))
  have e18400 : (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op (op b (op b b)) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e2530.symm.trans e2543).trans (congrArg (fun t => op t (op (op (op b (op b b)) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e2443 : (op b b) = (op b (op (op b b) (op (op b b) (op (op b b) (op b b))))) := h (op b b) b b
  have e18496 : b = (op (op b b) (op (op b b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e2443.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e18497 : (op (op b (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op b (op b b)) b) := congrArg (op (op b (op b b))) e18496.symm
  have e2531 : (op b b) = (op (op b b) (op (op b (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) b
  have e18412 : (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op b (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e2530.symm.trans e2531).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e20924 : b = (op (op b (op b b)) (op b b)) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b (op b b)))).trans (((e18497.symm.trans e18412.symm).trans e20856).trans (congrArg (fun t => op t (op (op b (op b b)) (op b b))) (Eq.refl (op b (op b b))))))
  have e20925 : (op (op (op b (op b b)) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op b b) := congr (congrArg op e20924.symm) e18496.symm
  have e20926 : (op (op a b) (op (op b (op a b)) (op (op b b) (op (op b b) (op (op a b) (op a b)))))) = (op (op a b) (op b b)) := congrArg (op (op a b)) ((((e18454.symm.trans e20857).trans e20856.symm).trans e18400).trans e20925)
  have e20927 : (op (op (op a b) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op b b) b) := congr (congrArg op (e20926.symm.trans e2487.symm)) e18496.symm
  have e2533 : (op b b) = (op (op b b) (op (op (op a b) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op a b)
  have e18410 : (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) = (op (op (op a b) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e2530.symm.trans e2533).trans (congrArg (fun t => op t (op (op (op a b) (op b b)) (op (op b b) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e10626 : (op (op b b) b) = (op (op (op b b) b) (op (op a (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) := h (op (op b b) b) (op (op b b) b) a
  have e10627 : (op (op b b) b) = (op (op (op b b) b) (op (op b (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) := h (op (op b b) b) (op (op b b) b) b
  have e10668 : (op (op a (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))))) = (op (op b (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e10626.symm.trans e10627).trans (congrArg (fun t => op t (op (op b (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b)))))
  have e10647 : (op (op b b) b) = (op (op (op b b) b) (op (op (op (op b b) b) (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) := h (op (op b b) b) (op (op b b) b) (op (op b b) b)
  have e10648 : (op (op a (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e10626.symm.trans e10647).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b)))))
  have e20928 : (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))) = (op (op b b) (op (op (op b b) b) (op (op b b) b))) := congrArg (fun t => op t (op (op (op b b) b) (op (op b b) b))) (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)
  have e20929 : (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) e20928
  have e20930 : (op (op (op (op b b) b) (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b))))) := congrArg (op (op (op (op b b) b) (op (op b b) b))) e20929
  have e2882 : (op b b) = (op (op (op b b) b) (op (op a (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))))) := h (op b b) (op (op b b) b) a
  have e2903 : (op b b) = (op (op (op b b) b) (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))))) := h (op b b) (op (op b b) b) (op (op b b) b)
  have e18056 : (op (op a (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b))))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e2882.symm.trans e2903).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b)))))
  have e6319 : (op b (op b b)) = (op b (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b (op b b)
  have e14788 : (op b b) = (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6319.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20852 : (op (op a (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b))))) = (op (op b (op b b)) (op (op b (op b b)) (op b b))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e2882.symm.trans e14788).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op b b)))) (Eq.refl (op (op b b) b)))))
  have e20931 : (op (op (op b b) b) (op (op b (op (op b b) b)) (op (op (op b b) b) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) b)))))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((((e10668.symm.trans e10648).trans e20930).trans e18056.symm).trans e20852).trans e20856.symm).trans e18400).trans e20925)
  have e20932 : (op (op (op b b) b) (op (op b b) (op b b))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((e20931.symm.trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20933 : (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) ((((((e20932.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20934 : (op (op a (op b b)) (op (op b (op a (op b b))) (op b (op b (op (op a (op b b)) (op a (op b b))))))) = (op (op a (op b b)) (op b b)) := congrArg (op (op a (op b b))) ((((((((e20188.symm.trans e20837).trans e20933).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20935 : (op (op (op a (op b b)) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) = (op b (op b b)) := congr (congrArg op (e20934.symm.trans e683.symm)) ((((((e20933.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e6403 : (op b (op b b)) = (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) := h (op b (op b b)) (op b b) b
  have e6402 : (op b (op b b)) = (op (op b b) (op (op a (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) := h (op b (op b b)) (op b b) a
  have e14708 : (op (op a (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b))))) = (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e6402.symm.trans e6403).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e6423 : (op b (op b b)) = (op (op b b) (op (op (op (op b b) b) (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) := h (op b (op b b)) (op b b) (op (op b b) b)
  have e14688 : (op (op a (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b))))) = (op (op (op (op b b) b) (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e6402.symm.trans e6423).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e20984 : (op (op b (op b b)) (op (op b b) (op b b))) = (op b (op b b)) := congr (congrArg op (e20935.symm.trans e10996.symm)) (((((e20931.symm.trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20985 : (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))) = (op b b) := congr (congrArg op (e20935.symm.trans e10996.symm)) ((e20984.trans e20935.symm).trans e10996.symm)
  have e20986 : (op (op (op (op b b) b) (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b))))) = (op (op (op (op b b) b) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) := congrArg (op (op (op (op b b) b) (op b b))) (((((((e20985.trans e20925.symm).trans e18400.symm).trans e18410).trans e20927).trans e10627).trans e20931).trans e20933.symm)
  have e10295 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) := h (op (op b b) b) (op b b) (op (op b b) b)
  have e10984 : b = (op (op (op (op b b) b) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10295.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op (op (op b b) b) (op (op (op b b) b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e20987 : (op (op b b) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op b b)) (op (op b b) (op b b)))))) = (op (op b b) b) := congrArg (op (op b b)) (((e14708.symm.trans e14688).trans e20986).trans e10984.symm)
  have e8250 : (op (op a b) b) = (op b (op (op a b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) := h (op (op a b) b) b a
  have e12941 : (op (op a b) (op (op (op a b) b) (op (op (op a b) b) (op b b)))) = (op (op b b) (op (op (op a b) b) (op (op (op a b) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) (Eq.refl b)).trans ((e8250.symm.trans e8251).trans (congrArg (fun t => op t (op (op b b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) (Eq.refl b))))
  have e8271 : (op (op a b) b) = (op b (op (op (op (op b b) b) b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) := h (op (op a b) b) b (op (op b b) b)
  have e12921 : (op (op a b) (op (op (op a b) b) (op (op (op a b) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op (op a b) b) (op (op (op a b) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) (Eq.refl b)).trans ((e8250.symm.trans e8271).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) (Eq.refl b))))
  have e9570 : (op (op b a) b) = (op (op (op a b) b) (op (op a (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) := h (op (op b a) b) (op (op a b) b) a
  have e9571 : (op (op b a) b) = (op (op (op a b) b) (op (op b (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) := h (op (op b a) b) (op (op a b) b) b
  have e11678 : (op (op a (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))))) = (op (op b (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e9570.symm.trans e9571).trans (congrArg (fun t => op t (op (op b (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b)))))
  have e9591 : (op (op b a) b) = (op (op (op a b) b) (op (op (op (op b b) b) (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) := h (op (op b a) b) (op (op a b) b) (op (op b b) b)
  have e11658 : (op (op a (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))))) = (op (op (op (op b b) b) (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e9570.symm.trans e9591).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b)))))
  have e9219 : (op (op b a) b) = (op b (op (op b b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) := h (op (op b a) b) b b
  have e9218 : (op (op b a) b) = (op b (op (op a b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) := h (op (op b a) b) b a
  have e12015 : (op (op a b) (op (op (op b a) b) (op (op (op b a) b) (op b b)))) = (op (op b b) (op (op (op b a) b) (op (op (op b a) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) (Eq.refl b)).trans ((e9218.symm.trans e9219).trans (congrArg (fun t => op t (op (op b b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) (Eq.refl b))))
  have e9239 : (op (op b a) b) = (op b (op (op (op (op b b) b) b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) := h (op (op b a) b) b (op (op b b) b)
  have e11995 : (op (op a b) (op (op (op b a) b) (op (op (op b a) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op (op b a) b) (op (op (op b a) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) (Eq.refl b)).trans ((e9218.symm.trans e9239).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) (Eq.refl b))))
  have e7678 : (op (op a a) b) = (op (op (op b a) b) (op (op a (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) := h (op (op a a) b) (op (op b a) b) a
  have e7679 : (op (op a a) b) = (op (op (op b a) b) (op (op b (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) := h (op (op a a) b) (op (op b a) b) b
  have e13488 : (op (op a (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))))) = (op (op b (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))))) := hinjL (op (op b a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b))).trans ((e7678.symm.trans e7679).trans (congrArg (fun t => op t (op (op b (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b)))))
  have e7699 : (op (op a a) b) = (op (op (op b a) b) (op (op (op (op b b) b) (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) := h (op (op a a) b) (op (op b a) b) (op (op b b) b)
  have e13468 : (op (op a (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))))) = (op (op (op (op b b) b) (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))))) := hinjL (op (op b a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b))).trans ((e7678.symm.trans e7699).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b)))))
  have e7283 : (op (op a a) b) = (op b (op (op b b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) := h (op (op a a) b) b b
  have e7282 : (op (op a a) b) = (op b (op (op a b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) := h (op (op a a) b) b a
  have e13867 : (op (op a b) (op (op (op a a) b) (op (op (op a a) b) (op b b)))) = (op (op b b) (op (op (op a a) b) (op (op (op a a) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) (Eq.refl b)).trans ((e7282.symm.trans e7283).trans (congrArg (fun t => op t (op (op b b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) (Eq.refl b))))
  have e7303 : (op (op a a) b) = (op b (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) := h (op (op a a) b) b (op (op b b) b)
  have e13847 : (op (op a b) (op (op (op a a) b) (op (op (op a a) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op a a) b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) (Eq.refl b)).trans ((e7282.symm.trans e7303).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) (Eq.refl b))))
  have e6622 : (op b (op b b)) = (op (op (op a a) b) (op (op a (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) := h (op b (op b b)) (op (op a a) b) a
  have e6623 : (op b (op b b)) = (op (op (op a a) b) (op (op b (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) := h (op b (op b b)) (op (op a a) b) b
  have e14498 : (op (op a (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))))) = (op (op b (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))))) := hinjL (op (op a a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b))).trans ((e6622.symm.trans e6623).trans (congrArg (fun t => op t (op (op b (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b)))))
  have e6643 : (op b (op b b)) = (op (op (op a a) b) (op (op (op (op b b) b) (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) := h (op b (op b b)) (op (op a a) b) (op (op b b) b)
  have e14478 : (op (op a (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))))) = (op (op (op (op b b) b) (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))))) := hinjL (op (op a a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b))).trans ((e6622.symm.trans e6643).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b)))))
  have e20954 : (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))) = (op b (op (op (op a a) b) (op (op a a) b))) := congrArg (fun t => op t (op (op (op a a) b) (op (op a a) b))) (e20935.symm.trans e10996.symm)
  have e20955 : (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))) = (op b (op b (op (op (op a a) b) (op (op a a) b)))) := congr (congrArg op (e20935.symm.trans e10996.symm)) e20954
  have e20956 : (op (op (op (op b b) b) (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b))))) = (op (op (op (op b b) b) (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b))))) := congrArg (op (op (op (op b b) b) (op (op a a) b))) e20955
  have e814 : b = (op (op (op a a) b) (op (op a (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b)))))) := h b (op (op a a) b) a
  have e835 : b = (op (op (op a a) b) (op (op (op (op b b) b) (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b)))))) := h b (op (op a a) b) (op (op b b) b)
  have e20042 : (op (op a (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b))))) = (op (op (op (op b b) b) (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b))))) := hinjL (op (op a a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b))).trans ((e814.symm.trans e835).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b)))))
  have e2444 : (op b b) = (op b (op (op (op a a) b) (op (op b b) (op (op b b) (op b b))))) := h (op b b) b (op a a)
  have e18495 : b = (op (op (op a a) b) (op (op b b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e2444.trans (congrArg (fun t => op t (op (op (op a a) b) (op (op b b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e20903 : (op (op a (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b))))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op a a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a a) b)) (op b (op b (op (op (op a a) b) (op (op a a) b)))))) (Eq.refl (op (op a a) b))).trans ((e814.symm.trans e18495).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op a a) b)))))
  have e946 : b = (op (op (op b b) b) (op (op a (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b)))))) := h b (op (op b b) b) a
  have e2447 : (op b b) = (op b (op (op (op b b) b) (op (op b b) (op (op b b) (op b b))))) := h (op b b) b (op b b)
  have e18492 : b = (op (op (op b b) b) (op (op b b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e2447.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e20900 : (op (op a (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b))))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e946.symm.trans e18492).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) b)))))
  have e967 : b = (op (op (op b b) b) (op (op (op (op b b) b) (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b)))))) := h b (op (op b b) b) (op (op b b) b)
  have e19916 : (op (op a (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b))))) := hinjL (op (op b b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b))).trans ((e946.symm.trans e967).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b)))))) (Eq.refl (op (op b b) b)))))
  have e20936 : (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b))) = (op b (op (op (op b b) b) (op (op b b) b))) := congrArg (fun t => op t (op (op (op b b) b) (op (op b b) b))) (e20935.symm.trans e10996.symm)
  have e20937 : (op (op b (op b b)) (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b)))) = (op b (op b (op (op (op b b) b) (op (op b b) b)))) := congr (congrArg op (e20935.symm.trans e10996.symm)) e20936
  have e20938 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op b (op b (op (op (op b b) b) (op (op b b) b))))) := congrArg (op (op (op (op b b) b) (op (op b b) b))) e20937
  have e20988 : (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b))) = (op (op b b) (op (op (op b b) b) (op (op b b) b))) := congrArg (fun t => op t (op (op (op b b) b) (op (op b b) b))) (((((e6403.trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20989 : (op (op b (op b b)) (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b)))) = (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b)))) := congr (congrArg op (((((e6403.trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e20988
  have e20990 : (op (op (op (op b b) b) (op (op b b) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op b b) b) (op (op b b) b))))) = (op (op (op (op b b) b) (op (op b b) b)) (op (op b b) (op (op b b) (op (op (op b b) b) (op (op b b) b))))) := congrArg (op (op (op (op b b) b) (op (op b b) b))) e20989
  have e20991 : (op (op (op a a) b) (op (op b (op (op a a) b)) (op (op b (op b b)) (op (op b (op b b)) (op (op (op a a) b) (op (op a a) b)))))) = (op (op (op a a) b) (op b b)) := congrArg (op (op (op a a) b)) (((((((((((((e14498.symm.trans e14478).trans e20956).trans e20042.symm).trans e20903).trans e20900.symm).trans e19916).trans e20938.symm).trans e20990).trans e18056.symm).trans e20852).trans e20856.symm).trans e18400).trans e20925)
  have e20992 : (op (op (op a a) b) (op (op (op a a) b) (op b b))) = (op (op (op a a) b) (op b b)) := congrArg (op (op (op a a) b)) (((((((e20991.symm.trans e6623.symm).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e20993 : (op (op (op (op b b) b) b) (op (op (op a a) b) (op (op (op a a) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := congrArg (op (op (op (op b b) b) b)) (((((((e20992.trans e20991.symm).trans e6623.symm).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e20856)
  have e6335 : (op b (op b b)) = (op b (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b (op (op b b) b)
  have e14772 : (op b b) = (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6335.trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20994 : (op b (op (op b b) (op (op (op a a) b) (op (op (op a a) b) (op b b))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e10996.trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((e13867.symm.trans e13847).trans e20993).trans e14772.symm)
  have e21001 : (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))) = (op (op b b) (op (op (op b a) b) (op (op b a) b))) := congrArg (fun t => op t (op (op (op b a) b) (op (op b a) b))) (((((((e7283.trans e20994).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21002 : (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))) = (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))) := congr (congrArg op (((((((e7283.trans e20994).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e21001
  have e21003 : (op (op (op (op b b) b) (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b))))) = (op (op (op (op b b) b) (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b))))) := congrArg (op (op (op (op b b) b) (op (op b a) b))) e21002
  have e2838 : (op b b) = (op (op (op b a) b) (op (op a (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))))) := h (op b b) (op (op b a) b) a
  have e2859 : (op b b) = (op (op (op b a) b) (op (op (op (op b b) b) (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))))) := h (op b b) (op (op b a) b) (op (op b b) b)
  have e18098 : (op (op a (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b))))) = (op (op (op (op b b) b) (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b))))) := hinjL (op (op b a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b))).trans ((e2838.symm.trans e2859).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b)))))
  have e6318 : (op b (op b b)) = (op b (op (op (op b a) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b (op b a)
  have e14789 : (op b b) = (op (op (op b a) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6318.trans (congrArg (fun t => op t (op (op (op b a) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20853 : (op (op a (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b))))) = (op (op b (op b b)) (op (op b (op b b)) (op b b))) := hinjL (op (op b a) b) _ _ ((congrArg (fun t => op t (op (op a (op (op b a) b)) (op (op b b) (op (op b b) (op (op (op b a) b) (op (op b a) b)))))) (Eq.refl (op (op b a) b))).trans ((e2838.symm.trans e14789).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op b b)))) (Eq.refl (op (op b a) b)))))
  have e21004 : (op (op (op b a) b) (op (op b (op (op b a) b)) (op (op (op a a) b) (op (op (op a a) b) (op (op (op b a) b) (op (op b a) b)))))) = (op (op (op b a) b) (op b b)) := congrArg (op (op (op b a) b)) (((((((e13488.symm.trans e13468).trans e21003).trans e18098.symm).trans e20853).trans e20856.symm).trans e18400).trans e20925)
  have e21005 : (op (op (op b a) b) (op (op (op b a) b) (op b b))) = (op (op (op b a) b) (op b b)) := congrArg (op (op (op b a) b)) (((((((((e21004.symm.trans e7679.symm).trans e7283).trans e20994).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21006 : (op (op (op (op b b) b) b) (op (op (op b a) b) (op (op (op b a) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := congrArg (op (op (op (op b b) b) b)) (((((((((e21005.trans e21004.symm).trans e7679.symm).trans e7283).trans e20994).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e20856)
  have e21007 : (op b (op (op b b) (op (op (op b a) b) (op (op (op b a) b) (op b b))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e10996.trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((e12015.symm.trans e11995).trans e21006).trans e14772.symm)
  have e21020 : (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))) = (op (op b b) (op (op (op a b) b) (op (op a b) b))) := congrArg (fun t => op t (op (op (op a b) b) (op (op a b) b))) (((((((e9219.trans e21007).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21021 : (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))) = (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))) := congr (congrArg op (((((((e9219.trans e21007).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e21020
  have e21022 : (op (op (op (op b b) b) (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b))))) = (op (op (op (op b b) b) (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b))))) := congrArg (op (op (op (op b b) b) (op (op a b) b))) e21021
  have e2794 : (op b b) = (op (op (op a b) b) (op (op a (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))))) := h (op b b) (op (op a b) b) a
  have e2815 : (op b b) = (op (op (op a b) b) (op (op (op (op b b) b) (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))))) := h (op b b) (op (op a b) b) (op (op b b) b)
  have e18140 : (op (op a (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b))))) = (op (op (op (op b b) b) (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b))))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e2794.symm.trans e2815).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b)))))
  have e6317 : (op b (op b b)) = (op b (op (op (op a b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) := h (op b (op b b)) b (op a b)
  have e14790 : (op b b) = (op (op (op a b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6317.trans (congrArg (fun t => op t (op (op (op a b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e20854 : (op (op a (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b))))) = (op (op b (op b b)) (op (op b (op b b)) (op b b))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op b b) (op (op b b) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e2794.symm.trans e14790).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b (op b b)) (op b b)))) (Eq.refl (op (op a b) b)))))
  have e21023 : (op (op (op a b) b) (op (op b (op (op a b) b)) (op (op (op b a) b) (op (op (op b a) b) (op (op (op a b) b) (op (op a b) b)))))) = (op (op (op a b) b) (op b b)) := congrArg (op (op (op a b) b)) (((((((e11678.symm.trans e11658).trans e21022).trans e18140.symm).trans e20854).trans e20856.symm).trans e18400).trans e20925)
  have e21024 : (op (op (op a b) b) (op (op (op a b) b) (op b b))) = (op (op (op a b) b) (op b b)) := congrArg (op (op (op a b) b)) (((((((((e21023.symm.trans e9571.symm).trans e9219).trans e21007).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21025 : (op (op (op (op b b) b) b) (op (op (op a b) b) (op (op (op a b) b) (op b b)))) = (op (op (op (op b b) b) b) (op (op b (op b b)) (op (op b (op b b)) (op b b)))) := congrArg (op (op (op (op b b) b) b)) (((((((((e21024.trans e21023.symm).trans e9571.symm).trans e9219).trans e21007).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e20856)
  have e21026 : (op b (op (op b b) (op (op (op a b) b) (op (op (op a b) b) (op b b))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e10996.trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((e12941.symm.trans e12921).trans e21025).trans e14772.symm)
  have e4730 : (op a (op b b)) = (op (op (op a b) b) (op (op a (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) := h (op a (op b b)) (op (op a b) b) a
  have e16308 : (op (op a (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))))) = (op (op b (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e4730.symm.trans e4731).trans (congrArg (fun t => op t (op (op b (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b)))))
  have e4751 : (op a (op b b)) = (op (op (op a b) b) (op (op (op (op b b) b) (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) := h (op a (op b b)) (op (op a b) b) (op (op b b) b)
  have e16288 : (op (op a (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))))) = (op (op (op (op b b) b) (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))))) := hinjL (op (op a b) b) _ _ ((congrArg (fun t => op t (op (op a (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b))).trans ((e4730.symm.trans e4751).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) (Eq.refl (op (op a b) b)))))
  have e21090 : (op (op (op b b) b) (op (op a b) b)) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21110 : (op (op (op a b) b) (op (op a b) b)) = (op (op b b) (op b b)) := congr (congrArg op (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21146 : (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))) = (op (op a (op b b)) (op b b)) := congrArg (op (op a (op b b))) ((((((e21110.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21147 : (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))) = (op (op a (op b b)) (op b b)) := congrArg (op (op a (op b b))) ((((((((((e21146.trans e20934.symm).trans e683.symm).trans e10996).trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21148 : (op (op (op (op b b) b) (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b))))) = (op (op b b) (op b b)) := congr (congrArg op ((((((e21090.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((((e21147.trans e20934.symm).trans e683.symm).trans e10996).trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21149 : (op (op (op a b) b) (op (op b (op (op a b) b)) (op (op a (op b b)) (op (op a (op b b)) (op (op (op a b) b) (op (op a b) b)))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((e16308.symm.trans e16288).trans e21148).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e3586 : (op a (op a b)) = (op (op a (op b b)) (op (op a (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op a (op a b)) (op a (op b b)) a
  have e17402 : (op (op a (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op b (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e3586.symm.trans e3587).trans (congrArg (fun t => op t (op (op b (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e3607 : (op a (op a b)) = (op (op a (op b b)) (op (op (op (op b b) b) (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op a (op a b)) (op a (op b b)) (op (op b b) b)
  have e17382 : (op (op a (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op (op (op b b) b) (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e3586.symm.trans e3607).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e21220 : (op (op (op b b) b) (op a (op b b))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21240 : (op (op a (op b b)) (op a (op b b))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21279 : (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))) = (op (op a (op a b)) (op b b)) := congrArg (op (op a (op a b))) ((((((e21240.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e5523 : (op b (op a b)) = (op (op a (op b b)) (op (op b (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op b (op a b)) (op a (op b b)) b
  have e5522 : (op b (op a b)) = (op (op a (op b b)) (op (op a (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op b (op a b)) (op a (op b b)) a
  have e15550 : (op (op a (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op b (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e5522.symm.trans e5523).trans (congrArg (fun t => op t (op (op b (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e5543 : (op b (op a b)) = (op (op a (op b b)) (op (op (op (op b b) b) (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) := h (op b (op a b)) (op a (op b b)) (op (op b b) b)
  have e15530 : (op (op a (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op (op (op b b) b) (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e5522.symm.trans e5543).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e21270 : (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))) = (op (op b (op a b)) (op b b)) := congrArg (op (op b (op a b))) ((((((e21240.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21271 : (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))) = (op (op b (op a b)) (op (op b (op a b)) (op b b))) := congrArg (op (op b (op a b))) e21270
  have e21272 : (op (op (op (op b b) b) (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op b b) (op (op b (op a b)) (op (op b (op a b)) (op b b)))) := congr (congrArg op ((((((e21220.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e21271
  have e5347 : (op b (op a b)) = (op b (op (op b b) (op (op b (op a b)) (op (op b (op a b)) (op b b))))) := h (op b (op a b)) b b
  have e15718 : (op a b) = (op (op b b) (op (op b (op a b)) (op (op b (op a b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl b)).trans (e5347.trans (congrArg (fun t => op t (op (op b b) (op (op b (op a b)) (op (op b (op a b)) (op b b))))) (Eq.refl b))))
  have e1651 : (op a b) = (op (op a (op b b)) (op (op b (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) := h (op a b) (op a (op b b)) b
  have e1650 : (op a b) = (op (op a (op b b)) (op (op a (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) := h (op a b) (op a (op b b)) a
  have e19260 : (op (op a (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b)))))) = (op (op b (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e1650.symm.trans e1651).trans (congrArg (fun t => op t (op (op b (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e1671 : (op a b) = (op (op a (op b b)) (op (op (op (op b b) b) (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) := h (op a b) (op a (op b b)) (op (op b b) b)
  have e19240 : (op (op a (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b)))))) = (op (op (op (op b b) b) (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b)))))) := hinjL (op a (op b b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b)))).trans ((e1650.symm.trans e1671).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) (Eq.refl (op a (op b b))))))
  have e21428 : (op (op a b) (op (op a (op b b)) (op a (op b b)))) = (op (op a b) (op b b)) := congrArg (op (op a b)) ((((((e21240.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21429 : (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))) = (op (op a b) (op b b)) := congrArg (op (op a b)) ((e21428.trans e20926.symm).trans e2487.symm)
  have e21430 : (op (op (op (op b b) b) (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b)))))) = (op (op b b) (op b b)) := congr (congrArg op ((((((e21220.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((e21429.trans e20926.symm).trans e2487.symm)
  have e21431 : (op (op a (op b b)) (op (op b (op a (op b b))) (op (op a b) (op (op a b) (op (op a (op b b)) (op a (op b b))))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((e19260.symm.trans e19240).trans e21430).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21432 : (op (op a (op b b)) (op (op b (op a (op b b))) (op (op b (op a b)) (op (op b (op a b)) (op (op a (op b b)) (op a (op b b))))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((((((((((e15550.symm.trans e15530).trans e21272).trans e15718.symm).trans e1651).trans e21431).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21480 : (op (op b (op a b)) (op (op a b) (op a b))) = (op (op b b) (op (op a b) (op a b))) := congrArg (fun t => op t (op (op a b) (op a b))) (((((((e5523.trans e21432).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21481 : (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b)))) = (op (op b b) (op (op b b) (op (op a b) (op a b)))) := congr (congrArg op (((((((e5523.trans e21432).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e21480
  have e21081 : (op (op (op a b) b) (op (op a b) (op a b))) = (op (op b b) (op (op a b) (op a b))) := congrArg (fun t => op t (op (op a b) (op a b))) (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21082 : (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))) = (op (op b b) (op (op b b) (op (op a b) (op a b)))) := congr (congrArg op (((((((e8251.trans e21026).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) e21081
  have e726 : b = (op (op b (op a b)) (op (op a (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b))))))) := h b (op b (op a b)) a
  have e8295 : (op (op a b) b) = (op (op a b) (op (op b (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))))) := h (op (op a b) b) (op a b) b
  have e12898 : b = (op (op b (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op a b))).trans (e8295.trans (congrArg (fun t => op t (op (op b (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))))) (Eq.refl (op a b)))))
  have e20844 : (op (op a (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b)))))) = (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))) := hinjL (op b (op a b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b))))))) (Eq.refl (op b (op a b)))).trans ((e726.symm.trans e12898).trans (congrArg (fun t => op t (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b))))) (Eq.refl (op b (op a b))))))
  have e747 : b = (op (op b (op a b)) (op (op (op (op b b) b) (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b))))))) := h b (op b (op a b)) (op (op b b) b)
  have e20126 : (op (op a (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b)))))) = (op (op (op (op b b) b) (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b)))))) := hinjL (op b (op a b)) _ _ ((congrArg (fun t => op t (op (op a (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b))))))) (Eq.refl (op b (op a b)))).trans ((e726.symm.trans e747).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b))))))) (Eq.refl (op b (op a b))))))
  have e20966 : (op (op b (op b b)) (op (op b (op a b)) (op b (op a b)))) = (op b (op (op b (op a b)) (op b (op a b)))) := congrArg (fun t => op t (op (op b (op a b)) (op b (op a b)))) (e20935.symm.trans e10996.symm)
  have e20967 : (op (op b (op b b)) (op (op b (op b b)) (op (op b (op a b)) (op b (op a b))))) = (op b (op b (op (op b (op a b)) (op b (op a b))))) := congr (congrArg op (e20935.symm.trans e10996.symm)) e20966
  have e20968 : (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op a b)) (op b (op a b)))))) = (op (op (op (op b b) b) (op b (op a b))) (op b (op b (op (op b (op a b)) (op b (op a b)))))) := congrArg (op (op (op (op b b) b) (op b (op a b)))) e20967
  have e21495 : (op (op (op b b) b) (op b (op a b))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((((e5523.trans e21432).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21513 : (op (op b (op a b)) (op b (op a b))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e5523.trans e21432).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((((((e5523.trans e21432).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21538 : (op (op b (op b b)) (op (op b (op a b)) (op b (op a b)))) = (op (op b b) (op b b)) := congr (congrArg op (((((e6403.trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((e21513.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21539 : (op (op b (op b b)) (op (op b (op b b)) (op (op b (op a b)) (op b (op a b))))) = (op (op b b) (op b b)) := congr (congrArg op (((((e6403.trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((e21538.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21540 : (op (op (op (op b b) b) (op b (op a b))) (op (op b (op b b)) (op (op b (op b b)) (op (op b (op a b)) (op b (op a b)))))) = (op (op b b) (op b b)) := congr (congrArg op ((((((e21495.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((e21539.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21541 : (op (op a (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b))))) = (op (op a (op a b)) (op b b)) := congrArg (op (op a (op a b))) (((((((((((e21481.trans e21082.symm).trans e20844.symm).trans e20126).trans e20968.symm).trans e21540).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e5390 : (op b (op a b)) = (op (op a b) (op (op a (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b)))))) := h (op b (op a b)) (op a b) a
  have e5411 : (op b (op a b)) = (op (op a b) (op (op (op (op b b) b) (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b)))))) := h (op b (op a b)) (op a b) (op (op b b) b)
  have e15656 : (op (op a (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b))))) = (op (op (op (op b b) b) (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op a (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b)))))) (Eq.refl (op a b))).trans ((e5390.symm.trans e5411).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b)))))) (Eq.refl (op a b)))))
  have e21482 : (op (op (op (op b b) b) (op a b)) (op (op b (op a b)) (op (op b (op a b)) (op (op a b) (op a b))))) = (op (op (op (op b b) b) (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b))))) := congrArg (op (op (op (op b b) b) (op a b))) (e21481.trans e21082.symm)
  have e8315 : (op (op a b) b) = (op (op a b) (op (op (op (op b b) b) (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))))) := h (op (op a b) b) (op a b) (op (op b b) b)
  have e12878 : b = (op (op (op (op b b) b) (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op a b))).trans (e8315.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a b)) (op (op (op a b) b) (op (op (op a b) b) (op (op a b) (op a b)))))) (Eq.refl (op a b)))))
  have e21542 : (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))) = (op (op a (op a b)) (op b b)) := congrArg (op (op a (op a b))) ((((((((((((e21279.trans e21541.symm).trans e15656).trans e21482).trans e12878.symm).trans e10996).trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21543 : (op (op (op (op b b) b) (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b)))))) = (op (op b b) (op b b)) := congr (congrArg op ((((((e21220.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((((((e21542.trans e21541.symm).trans e15656).trans e21482).trans e12878.symm).trans e10996).trans e20935).trans e6403).trans e20987).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21544 : (op (op a (op b b)) (op (op b (op a (op b b))) (op (op a (op a b)) (op (op a (op a b)) (op (op a (op b b)) (op a (op b b))))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e4731.trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((e17402.symm.trans e17382).trans e21543).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e154 : a = (op (op a (op a b)) (op (op a (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) := h a (op a (op a b)) a
  have e20690 : (op (op a (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b)))))) = (op (op b (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b)))))) := hinjL (op a (op a b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) (Eq.refl (op a (op a b)))).trans ((e154.symm.trans e155).trans (congrArg (fun t => op t (op (op b (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) (Eq.refl (op a (op a b))))))
  have e175 : a = (op (op a (op a b)) (op (op (op (op b b) b) (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) := h a (op a (op a b)) (op (op b b) b)
  have e20670 : (op (op a (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b)))))) = (op (op (op (op b b) b) (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b)))))) := hinjL (op a (op a b)) _ _ ((congrArg (fun t => op t (op (op a (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) (Eq.refl (op a (op a b)))).trans ((e154.symm.trans e175).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) (Eq.refl (op a (op a b))))))
  have e21610 : (op (op (op b b) b) (op a (op a b))) = (op (op b b) (op b b)) := congr (congrArg op (((e20927.symm.trans e18410.symm).trans e18400).trans e20925)) (((((((e3587.trans e21544).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21629 : (op (op a (op a b)) (op a (op a b))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e3587.trans e21544).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) (((((((e3587.trans e21544).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21674 : (op a (op (op a (op a b)) (op a (op a b)))) = (op a (op b b)) := congrArg (op a) ((((((e21629.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21675 : (op a (op a (op (op a (op a b)) (op a (op a b))))) = (op a (op b b)) := congrArg (op a) ((((((((e21674.trans e4731).trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21676 : (op (op (op (op b b) b) (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b)))))) = (op (op b b) (op b b)) := congr (congrArg op ((((((e21610.trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((e21675.trans e4731).trans e21149).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  have e21677 : (op (op a (op a b)) (op (op b (op a (op a b))) (op a (op a (op (op a (op a b)) (op a (op a b))))))) = (op (op b b) (op b b)) := congr (congrArg op (((((((e3587.trans e21544).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)) ((((((((e20690.symm.trans e20670).trans e21676).trans e20931.symm).trans e10627.symm).trans e20927.symm).trans e18410.symm).trans e18400).trans e20925)
  exact (((((((e155.trans e21677).trans e20931.symm).trans e10627.symm).trans e20987.symm).trans e6403.symm).trans e20935.symm).trans e10996.symm)

end AustinCert.H0165.CollapsePart

theorem AustinCert.H0165.model_half : _root_.AustinCert.H0165.ModelHalf :=
  _root_.AustinCert.H0165.ModelPart.solution

theorem AustinCert.H0165.finite_collapse_half : _root_.AustinCert.H0165.FiniteCollapseHalf :=
  fun M inst op h => @_root_.AustinCert.H0165.CollapsePart.finite_collapse M inst op h

theorem AustinCert.H0165.austin : _root_.AustinCert.H0165.Austin :=
  ⟨_root_.AustinCert.H0165.model_half, _root_.AustinCert.H0165.finite_collapse_half⟩

#print axioms AustinCert.H0165.austin
#print axioms AustinCert.H0165.model_half
