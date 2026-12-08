import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Austin certificate H0170: `x = y*(x*(y*((y*(y*y))*(z*y))))`

Assembled by p8/austincert.py (austincert v1.1 (G1, 2026-11-20)) at 2026-11-20 13:36:16 (system clock).  Kind: full.
Class key (renaming, duality): `((((x*y)*((x*x)*x))*x)*z)*x = z`.
target_id: H0170
note: ALPS hard tier; both halves kernel-checked
model part: H0170_model_clause.lean  sha256 872345e63333a16567081eff084a00445c28069ca04c3f1108947738944c83c7  form alps  orientation law  producer: p8/austin_lean_b.py (clause with premises, depth 1); program S(z,y,h1) => C(y,<x,<y,<<y,<y,y>>,h1>>>,x) (law)
collapse part: H0170_collapse_fc.lean  sha256 f9d5a654b452adf7ad31e0987a2351b9d87485d4c03a104fddb789c1b4d58ba5  form canonical  orientation law  producer: p8/austincert.py fc v1 (G1)
The statements below are written by the assembler before any part; the parts are checked through the bridges at the end.
-/

namespace AustinCert.H0170

/-- The law `x = y*(x*(y*((y*(y*y))*(z*y))))` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op y (op x (op y (op (op y (op y y)) (op z y)))))

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf

end AustinCert.H0170

namespace AustinCert.H0170.ModelPart

namespace Problem

def Law {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = (op y (op x (op y (op (op y (op y y)) (op z y)))))

def AustinGoal : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

def TrivialGoal : Prop :=
  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b

end Problem

/- law: x = y*(x*(y*((y*(y*y))*(z*y))))   (clause model of the law) -/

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
  | mk {q0 q1 q2 q3 : Tree} : S q2 q1 q3 → C q1 (node q0 (node q1 (node (node q1 (node q1 q1)) q3))) q0
end

theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h

theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ q0 q1 q2 q3 : Tree, a = q1 ∧ b = (node q0 (node q1 (node (node q1 (node q1 q1)) q3))) ∧ o = q0 ∧ (q3 = node q2 q1 ∨ C q2 q1 q3) := by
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

theorem law (a0 a1 a2 : Tree) : op a1 (op a0 (op a1 (op (op a1 (op a1 a1)) (op a2 a1)))) = a0 := by
  have c1 := op_cases a1 a1
  generalize op a1 a1 = w1 at c1 ⊢
  have c2 := op_cases a1 w1
  generalize op a1 w1 = w2 at c2 ⊢
  have c3 := op_cases a2 a1
  generalize op a2 a1 = w3 at c3 ⊢
  have c4 := op_cases w2 w3
  generalize op w2 w3 = w4 at c4 ⊢
  have c5 := op_cases a1 w4
  generalize op a1 w4 = w5 at c5 ⊢
  have c6 := op_cases a0 w5
  generalize op a0 w5 = w6 at c6 ⊢
  (rcases c1 with c1 | c1) <;> (first | (subst c1) | ((obtain ⟨t1_0, t1_1, t1_2, t1_3, ea1, eb1, eo1, hp1_0⟩ := C_inv c1) <;> (cases ea1) <;> (cases eb1) <;> (cases eo1) <;> (rcases hp1_0 with hp1_0 | hp1_0) <;> (first | (have hq : _ = _ := hp1_0; clear hp1_0; cases hq) | ((obtain ⟨t2_0, t2_1, t2_2, t2_3, ea2, eb2, eo2, hp2_0⟩ := C_inv hp1_0) <;> (cases ea2) <;> (cases eb2) <;> (cases eo2) <;> (rcases hp2_0 with hp2_0 | hp2_0) <;> (first | (have hq : _ = _ := hp2_0; clear hp2_0; cases hq) | (skip))))))
    <;> (rcases c2 with c2 | c2) <;> (first | (subst c2) | ((obtain ⟨t3_0, t3_1, t3_2, t3_3, ea3, eb3, eo3, hp3_0⟩ := C_inv c2) <;> (cases ea3) <;> (cases eb3) <;> (cases eo3) <;> (rcases hp3_0 with hp3_0 | hp3_0) <;> (first | (have hq : _ = _ := hp3_0; clear hp3_0; cases hq) | ((obtain ⟨t4_0, t4_1, t4_2, t4_3, ea4, eb4, eo4, hp4_0⟩ := C_inv hp3_0) <;> (cases ea4) <;> (cases eb4) <;> (cases eo4) <;> (rcases hp4_0 with hp4_0 | hp4_0) <;> (first | (have hq : _ = _ := hp4_0; clear hp4_0; cases hq) | (skip))))))
    <;> (rcases c3 with c3 | c3) <;> (first | (subst c3) | ((obtain ⟨t5_0, t5_1, t5_2, t5_3, ea5, eb5, eo5, hp5_0⟩ := C_inv c3) <;> (cases ea5) <;> (cases eb5) <;> (cases eo5) <;> (rcases hp5_0 with hp5_0 | hp5_0) <;> (first | (have hq : _ = _ := hp5_0; clear hp5_0; cases hq) | ((obtain ⟨t6_0, t6_1, t6_2, t6_3, ea6, eb6, eo6, hp6_0⟩ := C_inv hp5_0) <;> (cases ea6) <;> (cases eb6) <;> (cases eo6) <;> (rcases hp6_0 with hp6_0 | hp6_0) <;> (first | (have hq : _ = _ := hp6_0; clear hp6_0; cases hq) | (skip))))))
    <;> (rcases c4 with c4 | c4) <;> (first | (subst c4) | ((obtain ⟨t7_0, t7_1, t7_2, t7_3, ea7, eb7, eo7, hp7_0⟩ := C_inv c4) <;> (cases ea7) <;> (cases eb7) <;> (cases eo7) <;> (rcases hp7_0 with hp7_0 | hp7_0) <;> (first | (have hq : _ = _ := hp7_0; clear hp7_0; cases hq) | ((obtain ⟨t8_0, t8_1, t8_2, t8_3, ea8, eb8, eo8, hp8_0⟩ := C_inv hp7_0) <;> (cases ea8) <;> (cases eb8) <;> (cases eo8) <;> (rcases hp8_0 with hp8_0 | hp8_0) <;> (first | (have hq : _ = _ := hp8_0; clear hp8_0; cases hq) | (skip))))))
    <;> (rcases c5 with c5 | c5) <;> (first | (subst c5) | ((obtain ⟨t9_0, t9_1, t9_2, t9_3, ea9, eb9, eo9, hp9_0⟩ := C_inv c5) <;> (cases ea9) <;> (cases eb9) <;> (cases eo9) <;> (rcases hp9_0 with hp9_0 | hp9_0) <;> (first | (have hq : _ = _ := hp9_0; clear hp9_0; cases hq) | ((obtain ⟨t10_0, t10_1, t10_2, t10_3, ea10, eb10, eo10, hp10_0⟩ := C_inv hp9_0) <;> (cases ea10) <;> (cases eb10) <;> (cases eo10) <;> (rcases hp10_0 with hp10_0 | hp10_0) <;> (first | (have hq : _ = _ := hp10_0; clear hp10_0; cases hq) | (skip))))))
    <;> (rcases c6 with c6 | c6) <;> (first | (subst c6) | ((obtain ⟨t11_0, t11_1, t11_2, t11_3, ea11, eb11, eo11, hp11_0⟩ := C_inv c6) <;> (cases ea11) <;> (cases eb11) <;> (cases eo11) <;> (rcases hp11_0 with hp11_0 | hp11_0) <;> (first | (have hq : _ = _ := hp11_0; clear hp11_0; cases hq) | ((obtain ⟨t12_0, t12_1, t12_2, t12_3, ea12, eb12, eo12, hp12_0⟩ := C_inv hp11_0) <;> (cases ea12) <;> (cases eb12) <;> (cases eo12) <;> (rcases hp12_0 with hp12_0 | hp12_0) <;> (first | (have hq : _ = _ := hp12_0; clear hp12_0; cases hq) | (skip))))))
    <;> (apply op_of_C; apply C.mk) <;> (first | (exact S.free _ _) | (apply S.exc; assumption))

end Tree

theorem solution : Problem.AustinGoal :=
  ⟨Tree, Tree.op, ⟨Tree.atom 0, Tree.atom 1, Tree.atom_ne⟩,
   fun x y z => (Tree.law x y z).symm⟩

example : Problem.AustinGoal := solution

#print axioms solution

end AustinCert.H0170.ModelPart

namespace AustinCert.H0170.CollapsePart

/-!
Finite-collapse part for `x = y*(x*(y*((y*(y*y))*(z*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:03:54.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 546, "merges": 545, "passes": 6, "seconds": 0.02}; 138 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op x (op y (op (op y (op y y)) (op z y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e1 : a = (op a (op a (op a (op (op a (op a a)) (op b a))))) := h a a b
  have e180 : (op b b) = (op a (op (op b b) (op a (op (op a (op a a)) (op a a))))) := h (op b b) a a
  have e181 : (op b b) = (op a (op (op b b) (op a (op (op a (op a a)) (op b a))))) := h (op b b) a b
  have e246 : (op (op b b) (op a (op (op a (op a a)) (op a a)))) = (op (op b b) (op a (op (op a (op a a)) (op b a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op (op a (op a a)) (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e181).trans (congrArg (fun t => op t (op (op b b) (op a (op (op a (op a a)) (op b a))))) (Eq.refl a))))
  have e430 : (op a (op (op a (op a a)) (op a a))) = (op a (op (op a (op a a)) (op b a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op a (op a a)) (op a a)))) (Eq.refl (op b b))).trans (e246.trans (congrArg (fun t => op t (op a (op (op a (op a a)) (op b a)))) (Eq.refl (op b b)))))
  have e185 : (op b b) = (op a (op (op b b) (op a (op (op a (op a a)) (op (op b b) a))))) := h (op b b) a (op b b)
  have e242 : (op (op b b) (op a (op (op a (op a a)) (op a a)))) = (op (op b b) (op a (op (op a (op a a)) (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t (op (op b b) (op a (op (op a (op a a)) (op a a))))) (Eq.refl a)).trans ((e180.symm.trans e185).trans (congrArg (fun t => op t (op (op b b) (op a (op (op a (op a a)) (op (op b b) a))))) (Eq.refl a))))
  have e426 : (op a (op (op a (op a a)) (op a a))) = (op a (op (op a (op a a)) (op (op b b) a))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op a (op a a)) (op a a)))) (Eq.refl (op b b))).trans (e242.trans (congrArg (fun t => op t (op a (op (op a (op a a)) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e54 : b = (op (op a b) (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) := h b (op a b) a
  have e113 : (op a b) = (op a (op (op a b) (op a (op (op a (op a a)) (op (op b b) a))))) := h (op a b) a (op b b)
  have e303 : b = (op (op a b) (op a (op (op a (op a a)) (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t b) (Eq.refl a)).trans (e113.trans (congrArg (fun t => op t (op (op a b) (op a (op (op a (op a a)) (op (op b b) a))))) (Eq.refl a))))
  have e432 : (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op a (op (op a (op a a)) (op (op b b) a))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e303).trans (congrArg (fun t => op t (op a (op (op a (op a a)) (op (op b b) a)))) (Eq.refl (op a b)))))
  have e55 : b = (op (op a b) (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b)))))) := h b (op a b) b
  have e354 : (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e55).trans (congrArg (fun t => op t (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e198 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) := h (op b b) (op a b) a
  have e199 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b)))))) := h (op b b) (op a b) b
  have e230 : (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e199).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b)))))) (Eq.refl (op a b)))))
  have e414 : (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) = (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) (Eq.refl (op b b))).trans (e230.trans (congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b))))) (Eq.refl (op b b)))))
  have e203 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b)))))) := h (op b b) (op a b) (op b b)
  have e226 : (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e203).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b)))))) (Eq.refl (op a b)))))
  have e410 : (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) = (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) (Eq.refl (op b b))).trans (e226.trans (congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b))))) (Eq.refl (op b b)))))
  have e66 : b = (op (op b b) (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) := h b (op b b) a
  have e186 : (op b b) = (op b (op (op b b) (op b (op (op b (op b b)) (op a b))))) := h (op b b) b a
  have e241 : b = (op (op b b) (op b (op (op b (op b b)) (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op (op b b) (op b (op (op b (op b b)) (op a b))))) (Eq.refl b))))
  have e425 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b (op b b)) (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e241).trans (congrArg (fun t => op t (op b (op (op b (op b b)) (op a b)))) (Eq.refl (op b b)))))
  have e187 : (op b b) = (op b (op (op b b) (op b (op (op b (op b b)) (op b b))))) := h (op b b) b b
  have e240 : b = (op (op b b) (op b (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op (op b b) (op b (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e424 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b (op b b)) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e240).trans (congrArg (fun t => op t (op b (op (op b (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e460 : (op (op b (op b b)) (op a b)) = (op (op b (op b b)) (op b b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op a b))) (Eq.refl b)).trans ((e425.symm.trans e424).trans (congrArg (fun t => op t (op (op b (op b b)) (op b b))) (Eq.refl b))))
  have e490 : (op a b) = (op b b) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl (op b (op b b)))).trans (e460.trans (congrArg (fun t => op t (op b b)) (Eq.refl (op b (op b b))))))
  have e210 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) := h (op b b) (op b b) a
  have e211 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b)))))) := h (op b b) (op b b) b
  have e220 : (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e211).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b)))))) (Eq.refl (op b b)))))
  have e404 : (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) (Eq.refl (op b b))).trans (e220.trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b))))) (Eq.refl (op b b)))))
  have e439 : (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))) = (op (op (op b b) (op (op b b) (op b b))) (op b (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) (Eq.refl (op b b))).trans (e404.trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op b (op b b)))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) (Eq.refl (op b b))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e435 : (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))) = (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) (Eq.refl (op b b))).trans (e400.trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e466 : (op a (op b b)) = (op (op b b) (op b b)) := hinjL (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e435.trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e214 : (op b b) = (op (op b b) (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b)))))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b)))))) (Eq.refl (op b b)))))
  have e401 : (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) (Eq.refl (op b b))).trans (e217.trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b))))) (Eq.refl (op b b)))))
  have e436 : (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))) = (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))) (Eq.refl (op b b))).trans (e401.trans (congrArg (fun t => op t (op (op (op b b) (op (op b b) (op b b))) (op (op b a) (op b b)))) (Eq.refl (op b b)))))
  have e467 : (op a (op b b)) = (op (op b a) (op b b)) := hinjL (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e436.trans (congrArg (fun t => op t (op (op b a) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e497 : (op (op b a) (op b b)) = (op (op b a) (op a b)) := congrArg (op (op b a)) e490.symm
  have e202 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b)))))) := h (op b b) (op a b) (op b a)
  have e227 : (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e202).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b)))))) (Eq.refl (op a b)))))
  have e411 : (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) = (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) (Eq.refl (op b b))).trans (e227.trans (congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b))))) (Eq.refl (op b b)))))
  have e446 : (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))) = (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) (Eq.refl (op a b))).trans (e411.trans (congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op (op b a) (op a b)))) (Eq.refl (op a b)))))
  have e477 : (op a (op a b)) = (op (op b a) (op a b)) := hinjL (op (op a b) (op (op a b) (op a b))) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b))))).trans (e446.trans (congrArg (fun t => op t (op (op b a) (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b)))))))
  have e201 : (op b b) = (op (op a b) (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b)))))) := h (op b b) (op a b) (op a b)
  have e228 : (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e198.symm.trans e201).trans (congrArg (fun t => op t (op (op b b) (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b)))))) (Eq.refl (op a b)))))
  have e412 : (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) = (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) (Eq.refl (op b b))).trans (e228.trans (congrArg (fun t => op t (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b))))) (Eq.refl (op b b)))))
  have e447 : (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))) = (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) (Eq.refl (op a b))).trans (e412.trans (congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op (op a b) (op a b)))) (Eq.refl (op a b)))))
  have e478 : (op a (op a b)) = (op (op a b) (op a b)) := hinjL (op (op a b) (op (op a b) (op a b))) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b))))).trans (e447.trans (congrArg (fun t => op t (op (op a b) (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b)))))))
  have e498 : (op (op b b) (op (op b b) (op b b))) = (op (op a b) (op (op a b) (op a b))) := congr (congrArg op e490.symm) ((((e466.symm.trans e467).trans e497).trans e477.symm).trans e478)
  have e445 : (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))) = (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))) (Eq.refl (op a b))).trans (e410.trans (congrArg (fun t => op t (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b)))) (Eq.refl (op a b)))))
  have e476 : (op a (op a b)) = (op (op b b) (op a b)) := hinjL (op (op a b) (op (op a b) (op a b))) _ _ ((congrArg (fun t => op t (op a (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b))))).trans (e445.trans (congrArg (fun t => op t (op (op b b) (op a b))) (Eq.refl (op (op a b) (op (op a b) (op a b)))))))
  have e499 : (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))) = (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b))) := congr (congrArg op e498) ((((e466.symm.trans e467).trans e497).trans e477.symm).trans e476)
  have e500 : (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op b (op b b)))) = (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op (op b b) (op a b)))) := congr (congrArg op e490.symm) ((e439.symm.trans e435).trans e499)
  have e504 : (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b))))) = (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) := congrArg (op b) ((((e414.symm.trans e410).trans e500.symm).trans e404.symm).trans e400)
  have e71 : b = (op (op b b) (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))))) := h b (op b b) (op b b)
  have e340 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e71).trans (congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e191 : (op b b) = (op b (op (op b b) (op b (op (op b (op b b)) (op (op b b) b))))) := h (op b b) b (op b b)
  have e236 : b = (op (op b b) (op b (op (op b (op b b)) (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op b b) (op b (op (op b (op b b)) (op (op b b) b))))) (Eq.refl b))))
  have e420 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b (op b b)) (op (op b b) b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e236).trans (congrArg (fun t => op t (op b (op (op b (op b b)) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e520 : (op a (op a (op (op a (op a a)) (op b a)))) = (op a (op b (op (op b (op b b)) (op (op b b) b)))) := congrArg (op a) ((((((e430.symm.trans e426).trans e432.symm).trans e354).trans e504).trans e340.symm).trans e420)
  have e519 : (op b (op a (op (op a (op a a)) (op b a)))) = (op b (op b (op (op b (op b b)) (op (op b b) b)))) := congrArg (op b) ((((((e430.symm.trans e426).trans e432.symm).trans e354).trans e504).trans e340.symm).trans e420)
  have e189 : (op b b) = (op b (op (op b b) (op b (op (op b (op b b)) (op (op a b) b))))) := h (op b b) b (op a b)
  have e238 : b = (op (op b b) (op b (op (op b (op b b)) (op (op a b) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e189.trans (congrArg (fun t => op t (op (op b b) (op b (op (op b (op b b)) (op (op a b) b))))) (Eq.refl b))))
  have e422 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b (op b b)) (op (op a b) b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e238).trans (congrArg (fun t => op t (op b (op (op b (op b b)) (op (op a b) b)))) (Eq.refl (op b b)))))
  have e458 : (op (op b (op b b)) (op a b)) = (op (op b (op b b)) (op (op a b) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op a b))) (Eq.refl b)).trans ((e425.symm.trans e422).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op a b) b))) (Eq.refl b))))
  have e488 : (op a b) = (op (op a b) b) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl (op b (op b b)))).trans (e458.trans (congrArg (fun t => op t (op (op a b) b)) (Eq.refl (op b (op b b))))))
  have e525 : b = (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) := hinjL (op a b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op a b))).trans (((e488.symm.trans e490).trans e215).trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))))) e490.symm)))
  have e529 : (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b))))) = (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b)))) := hinjL (op a b) _ _ ((congrArg (fun t => op t (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op a (op a b)))))) (Eq.refl (op a b))).trans ((e54.symm.trans e525).trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op (op b b) (op b b))))) e490.symm)))
  have e530 : (op b (op (op a b) (op (op (op a b) (op (op a b) (op a b))) (op b (op a b))))) = (op b (op b (op (op b (op b b)) (op (op b b) b)))) := congrArg (op b) (((((((((e414.symm.trans e410).trans e500.symm).trans e404.symm).trans e400).trans e529.symm).trans e354).trans e504).trans e340.symm).trans e420)
  have e531 : (op a (op b (op a (op (op a (op a a)) (op b a))))) = (op a (op b (op (op b (op b b)) (op (op b b) b)))) := congrArg (op a) ((((e519.trans e530.symm).trans e504).trans e340.symm).trans e420)
  have e37 : b = (op a (op b (op a (op (op a (op a a)) (op b a))))) := h b a b
  have e532 : (op a (op a (op a (op (op a (op a a)) (op b a))))) = (op a b) := congrArg (op a) ((e520.trans e531.symm).trans e37.symm)
  have e12 : a = (op (op a a) (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) := h a (op a a) a
  have e77 : (op a a) = (op a (op (op a a) (op a (op (op a (op a a)) (op (op b b) a))))) := h (op a a) a (op b b)
  have e334 : a = (op (op a a) (op a (op (op a (op a a)) (op (op b b) a)))) := hinjL a _ _ ((congrArg (fun t => op t a) (Eq.refl a)).trans (e77.trans (congrArg (fun t => op t (op (op a a) (op a (op (op a (op a a)) (op (op b b) a))))) (Eq.refl a))))
  have e433 : (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op a (op (op a (op a a)) (op (op b b) a))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e334).trans (congrArg (fun t => op t (op a (op (op a (op a a)) (op (op b b) a)))) (Eq.refl (op a a)))))
  have e17 : a = (op (op a a) (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))))) := h a (op a a) (op b b)
  have e385 : (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e17).trans (congrArg (fun t => op t (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))))) (Eq.refl (op a a)))))
  have e79 : (op a a) = (op b (op (op a a) (op b (op (op b (op b b)) (op b b))))) := h (op a a) b b
  have e78 : (op a a) = (op b (op (op a a) (op b (op (op b (op b b)) (op a b))))) := h (op a a) b a
  have e333 : (op (op a a) (op b (op (op b (op b b)) (op a b)))) = (op (op a a) (op b (op (op b (op b b)) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a a) (op b (op (op b (op b b)) (op a b))))) (Eq.refl b)).trans ((e78.symm.trans e79).trans (congrArg (fun t => op t (op (op a a) (op b (op (op b (op b b)) (op b b))))) (Eq.refl b))))
  have e83 : (op a a) = (op b (op (op a a) (op b (op (op b (op b b)) (op (op b b) b))))) := h (op a a) b (op b b)
  have e329 : (op (op a a) (op b (op (op b (op b b)) (op a b)))) = (op (op a a) (op b (op (op b (op b b)) (op (op b b) b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a a) (op b (op (op b (op b b)) (op a b))))) (Eq.refl b)).trans ((e78.symm.trans e83).trans (congrArg (fun t => op t (op (op a a) (op b (op (op b (op b b)) (op (op b b) b))))) (Eq.refl b))))
  have e13 : a = (op (op a a) (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))))) := h a (op a a) b
  have e389 : (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e12.symm.trans e13).trans (congrArg (fun t => op t (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))))) (Eq.refl (op a a)))))
  have e505 : (op (op a a) (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))))) = (op (op a a) (op b (op (op b (op b b)) (op (op b b) b)))) := congrArg (op (op a a)) ((((((e389.symm.trans e433).trans e432.symm).trans e354).trans e504).trans e340.symm).trans e420)
  have e506 : (op b (op (op a a) (op b (op (op b (op b b)) (op b b))))) = (op b a) := congrArg (op b) (((e333.symm.trans e329).trans e505.symm).trans e13.symm)
  have e192 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) := h (op b b) (op a a) a
  have e193 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))))) := h (op b b) (op a a) b
  have e235 : (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e192.symm.trans e193).trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))))) (Eq.refl (op a a)))))
  have e419 : (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) = (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) (Eq.refl (op b b))).trans (e235.trans (congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a))))) (Eq.refl (op b b)))))
  have e455 : (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))) = (op (op (op a a) (op (op a a) (op a a))) (op b (op a a))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) (Eq.refl (op a a))).trans (e419.trans (congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))) (Eq.refl (op a a)))))
  have e197 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))))) := h (op b b) (op a a) (op b b)
  have e231 : (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e192.symm.trans e197).trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))))) (Eq.refl (op a a)))))
  have e415 : (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) = (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) (Eq.refl (op b b))).trans (e231.trans (congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))))) (Eq.refl (op b b)))))
  have e451 : (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))) = (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) (Eq.refl (op a a))).trans (e415.trans (congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a)))) (Eq.refl (op a a)))))
  have e194 : (op b b) = (op (op a a) (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a)))))) := h (op b b) (op a a) (op a a)
  have e234 : (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) = (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))))) (Eq.refl (op a a))).trans ((e192.symm.trans e194).trans (congrArg (fun t => op t (op (op b b) (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a)))))) (Eq.refl (op a a)))))
  have e418 : (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) = (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))))) (Eq.refl (op b b))).trans (e234.trans (congrArg (fun t => op t (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a))))) (Eq.refl (op b b)))))
  have e454 : (op (op (op a a) (op (op a a) (op a a))) (op a (op a a))) = (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a))) := hinjL (op a a) _ _ ((congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op a (op a a)))) (Eq.refl (op a a))).trans (e418.trans (congrArg (fun t => op t (op (op (op a a) (op (op a a) (op a a))) (op (op a a) (op a a)))) (Eq.refl (op a a)))))
  have e484 : (op a (op a a)) = (op (op a a) (op a a)) := hinjL (op (op a a) (op (op a a) (op a a))) _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op a a) (op (op a a) (op a a))))).trans (e454.trans (congrArg (fun t => op t (op (op a a) (op a a))) (Eq.refl (op (op a a) (op (op a a) (op a a)))))))
  have e481 : (op a (op a a)) = (op (op b b) (op a a)) := hinjL (op (op a a) (op (op a a) (op a a))) _ _ ((congrArg (fun t => op t (op a (op a a))) (Eq.refl (op (op a a) (op (op a a) (op a a))))).trans (e451.trans (congrArg (fun t => op t (op (op b b) (op a a))) (Eq.refl (op (op a a) (op (op a a) (op a a)))))))
  have e510 : (op (op b b) (op a a)) = (op (op a b) (op b a)) := congr (congrArg op e490.symm) (e79.trans e506)
  have e204 : (op b b) = (op (op b a) (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))))) := h (op b b) (op b a) a
  have e207 : (op b b) = (op (op b a) (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a)))))) := h (op b b) (op b a) (op a b)
  have e223 : (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) = (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a))))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))))) (Eq.refl (op b a))).trans ((e204.symm.trans e207).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a)))))) (Eq.refl (op b a)))))
  have e407 : (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) = (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) (Eq.refl (op b b))).trans (e223.trans (congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a))))) (Eq.refl (op b b)))))
  have e442 : (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))) = (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) (Eq.refl (op b a))).trans (e407.trans (congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op (op a b) (op b a)))) (Eq.refl (op b a)))))
  have e473 : (op a (op b a)) = (op (op a b) (op b a)) := hinjL (op (op b a) (op (op b a) (op b a))) _ _ ((congrArg (fun t => op t (op a (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a))))).trans (e442.trans (congrArg (fun t => op t (op (op a b) (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a)))))))
  have e208 : (op b b) = (op (op b a) (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a)))))) := h (op b b) (op b a) (op b a)
  have e222 : (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) = (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a))))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))))) (Eq.refl (op b a))).trans ((e204.symm.trans e208).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a)))))) (Eq.refl (op b a)))))
  have e406 : (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) = (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) (Eq.refl (op b b))).trans (e222.trans (congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a))))) (Eq.refl (op b b)))))
  have e441 : (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))) = (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) (Eq.refl (op b a))).trans (e406.trans (congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op (op b a) (op b a)))) (Eq.refl (op b a)))))
  have e472 : (op a (op b a)) = (op (op b a) (op b a)) := hinjL (op (op b a) (op (op b a) (op b a))) _ _ ((congrArg (fun t => op t (op a (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a))))).trans (e441.trans (congrArg (fun t => op t (op (op b a) (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a)))))))
  have e511 : (op (op a a) (op (op a a) (op a a))) = (op (op b a) (op (op b a) (op b a))) := congr (congrArg op (e79.trans e506)) ((((e484.symm.trans e481).trans e510).trans e473.symm).trans e472)
  have e209 : (op b b) = (op (op b a) (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))))) := h (op b b) (op b a) (op b b)
  have e221 : (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) = (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))))) (Eq.refl (op b a))).trans ((e204.symm.trans e209).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))))) (Eq.refl (op b a)))))
  have e405 : (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) = (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))))) (Eq.refl (op b b))).trans (e221.trans (congrArg (fun t => op t (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))))) (Eq.refl (op b b)))))
  have e440 : (op (op (op b a) (op (op b a) (op b a))) (op a (op b a))) = (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))) := hinjL (op b a) _ _ ((congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op a (op b a)))) (Eq.refl (op b a))).trans (e405.trans (congrArg (fun t => op t (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))) (Eq.refl (op b a)))))
  have e471 : (op a (op b a)) = (op (op b b) (op b a)) := hinjL (op (op b a) (op (op b a) (op b a))) _ _ ((congrArg (fun t => op t (op a (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a))))).trans (e440.trans (congrArg (fun t => op t (op (op b b) (op b a))) (Eq.refl (op (op b a) (op (op b a) (op b a)))))))
  have e512 : (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))) = (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))) := congr (congrArg op e511) ((e510.trans e473.symm).trans e471)
  have e513 : (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op b (op a a)))) = (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))) := congr (congrArg op (e79.trans e506)) ((e455.symm.trans e451).trans e512)
  have e533 : (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))))) = (op a (op (op a a) (op (op (op a a) (op (op a a) (op a a))) (op (op b b) (op a a))))) := congr (congrArg op ((e490.symm.trans e532.symm).trans e1.symm)) ((e513.symm.trans e419.symm).trans e415)
  have e188 : (op b b) = (op b (op (op b b) (op b (op (op b (op b b)) (op (op a a) b))))) := h (op b b) b (op a a)
  have e239 : b = (op (op b b) (op b (op (op b (op b b)) (op (op a a) b)))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e188.trans (congrArg (fun t => op t (op (op b b) (op b (op (op b (op b b)) (op (op a a) b))))) (Eq.refl b))))
  have e423 : (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b))))) = (op b (op (op b (op b b)) (op (op a a) b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op b (op (op b b) (op (op (op b b) (op (op b b) (op b b))) (op a (op b b)))))) (Eq.refl (op b b))).trans ((e66.symm.trans e239).trans (congrArg (fun t => op t (op b (op (op b (op b b)) (op (op a a) b)))) (Eq.refl (op b b)))))
  have e459 : (op (op b (op b b)) (op a b)) = (op (op b (op b b)) (op (op a a) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op a b))) (Eq.refl b)).trans ((e425.symm.trans e423).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op a a) b))) (Eq.refl b))))
  have e489 : (op a b) = (op (op a a) b) := hinjL (op b (op b b)) _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl (op b (op b b)))).trans (e459.trans (congrArg (fun t => op t (op (op a a) b)) (Eq.refl (op b (op b b))))))
  have e526 : b = (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a))))) := hinjL (op a a) _ _ ((congrArg (fun t => op t b) (Eq.refl (op a a))).trans (((e489.symm.trans e490).trans e209).trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op (op (op b a) (op (op b a) (op b a))) (op (op b b) (op b a)))))) (e506.symm.trans e79.symm))))
  have e534 : (op a (op b (op a (op (op a (op a a)) (op b a))))) = (op a b) := congrArg (op a) (((((((e519.trans e530.symm).trans e354.symm).trans e432).trans e433.symm).trans e385).trans e533.symm).trans e526.symm)
  exact (((e1.trans e532).trans e534.symm).trans e37.symm)

end AustinCert.H0170.CollapsePart

theorem AustinCert.H0170.model_half : _root_.AustinCert.H0170.ModelHalf :=
  _root_.AustinCert.H0170.ModelPart.solution

theorem AustinCert.H0170.finite_collapse_half : _root_.AustinCert.H0170.FiniteCollapseHalf :=
  fun M inst op h => @_root_.AustinCert.H0170.CollapsePart.finite_collapse M inst op h

theorem AustinCert.H0170.austin : _root_.AustinCert.H0170.Austin :=
  ⟨_root_.AustinCert.H0170.model_half, _root_.AustinCert.H0170.finite_collapse_half⟩

#print axioms AustinCert.H0170.austin
#print axioms AustinCert.H0170.model_half
