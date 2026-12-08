import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*(x*x))*y)*y)*z)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:09:08.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22784, "merges": 22755, "passes": 2, "seconds": 1.17}; 24 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y (op x x)) y) y) z) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e23 : a = (op (op (op (op (op b (op a a)) b) b) b) b) := h a b b
  have e22 : a = (op (op (op (op (op b (op a a)) b) b) a) b) := h a b a
  have e20810 : (op (op (op (op b (op a a)) b) b) a) = (op (op (op (op b (op a a)) b) b) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b (op a a)) b) b) a)) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (op (op (op (op (op b (op a a)) b) b) b)) (Eq.refl b))))
  have e43 : a = (op (op (op (op (op b (op a a)) b) b) (op (op b b) b)) b) := h a b (op (op b b) b)
  have e20790 : (op (op (op (op b (op a a)) b) b) a) = (op (op (op (op b (op a a)) b) b) (op (op b b) b)) := hinjR b _ _ ((congrArg (op (op (op (op (op b (op a a)) b) b) a)) (Eq.refl b)).trans ((e22.symm.trans e43).trans (congrArg (op (op (op (op (op b (op a a)) b) b) (op (op b b) b))) (Eq.refl b))))
  have e2464 : (op b b) = (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) a) (op a a)) := h (op b b) (op a a) a
  have e2465 : (op b b) = (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) b) (op a a)) := h (op b b) (op a a) b
  have e18475 : (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) a) = (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) b) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) a)) (Eq.refl (op a a))).trans ((e2464.symm.trans e2465).trans (congrArg (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) b)) (Eq.refl (op a a)))))
  have e10188 : (op (op b b) b) = (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op a a)) b) := h (op (op b b) b) b (op a a)
  have e11087 : (op b b) = (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op a a)) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10188.trans (congrArg (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op a a))) (Eq.refl b))))
  have e20851 : (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) a) = (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) a)) (Eq.refl (op a a))).trans ((e2464.symm.trans e11087).trans (congrArg (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b)) (Eq.refl (op a a)))))
  have e10187 : (op (op b b) b) = (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) b) b) := h (op (op b b) b) b b
  have e11088 : (op b b) = (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) b) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10187.trans (congrArg (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) b)) (Eq.refl b))))
  have e20852 : b = (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e11088.trans (congrArg (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b)) (Eq.refl b))))
  have e20853 : (op (op (op (op (op (op a a) (op (op b b) (op b b))) (op a a)) (op a a)) b) (op a a)) = (op b (op a a)) := congrArg (fun t => op t (op a a)) ((e18475.symm.trans e20851).trans e20852.symm)
  have e21494 : (op (op b (op a a)) b) = (op (op b b) b) := congrArg (fun t => op t b) (e20853.symm.trans e2465.symm)
  have e20858 : (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op b (op a a))) = (op b (op b b)) := congr (congrArg op e20852.symm) (e20853.symm.trans e2465.symm)
  have e10196 : (op (op b b) b) = (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op b (op a a))) b) := h (op (op b b) b) b (op b (op a a))
  have e11079 : (op b b) = (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op b (op a a))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10196.trans (congrArg (op (op (op (op (op b (op (op (op b b) b) (op (op b b) b))) b) b) (op b (op a a)))) (Eq.refl b))))
  have e21346 : (op (op b (op b b)) b) = (op (op b b) b) := congrArg (fun t => op t b) (e20858.symm.trans e11079.symm)
  have e21495 : (op (op (op b (op a a)) b) b) = (op (op (op b (op b b)) b) b) := congrArg (fun t => op t b) (e21494.trans e21346.symm)
  have e21496 : (op (op (op (op b (op a a)) b) b) (op (op b b) b)) = (op (op (op (op b (op b b)) b) b) (op (op b b) b)) := congrArg (fun t => op t (op (op b b) b)) e21495
  have e21497 : (op (op (op (op (op b (op a a)) b) b) b) b) = (op (op (op (op (op b (op b b)) b) b) (op (op b b) b)) b) := congrArg (fun t => op t b) ((e20810.symm.trans e20790).trans e21496)
  have e527 : b = (op (op (op (op (op b (op b b)) b) b) (op (op b b) b)) b) := h b b (op (op b b) b)
  exact ((e23.trans e21497).trans e527.symm)
