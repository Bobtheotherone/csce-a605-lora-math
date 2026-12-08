import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((((y*z)*y)*z)*z)*((x*z)*x))*z`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:08:28.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 0, "universe": 2, "instances": 8, "truncated": false, "nodes": 34, "merges": 28, "passes": 4, "seconds": 0.0}; 11 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op (op y z) y) z) z) (op (op x z) x)) z)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q q p0).symm⟩)
  have e1 : a = (op (op (op (op (op (op a b) a) b) b) (op (op a b) a)) b) := h a a b
  have e3 : a = (op (op (op (op (op (op b b) b) b) b) (op (op a b) a)) b) := h a b b
  have e10 : (op (op (op (op (op a b) a) b) b) (op (op a b) a)) = (op (op (op (op (op b b) b) b) b) (op (op a b) a)) := hinjR b _ _ ((congrArg (op (op (op (op (op (op a b) a) b) b) (op (op a b) a))) (Eq.refl b)).trans ((e1.symm.trans e3).trans (congrArg (op (op (op (op (op (op b b) b) b) b) (op (op a b) a))) (Eq.refl b))))
  have e5 : b = (op (op (op (op (op (op a b) a) b) b) (op (op b b) b)) b) := h b a b
  have e7 : b = (op (op (op (op (op (op b b) b) b) b) (op (op b b) b)) b) := h b b b
  have e8 : (op (op (op (op (op a b) a) b) b) (op (op b b) b)) = (op (op (op (op (op b b) b) b) b) (op (op b b) b)) := hinjR b _ _ ((congrArg (op (op (op (op (op (op a b) a) b) b) (op (op b b) b))) (Eq.refl b)).trans ((e5.symm.trans e7).trans (congrArg (op (op (op (op (op (op b b) b) b) b) (op (op b b) b))) (Eq.refl b))))
  have e12 : (op (op (op (op a b) a) b) b) = (op (op (op (op b b) b) b) b) := hinjR (op (op b b) b) _ _ ((congrArg (op (op (op (op (op a b) a) b) b)) (Eq.refl (op (op b b) b))).trans (e8.trans (congrArg (op (op (op (op (op b b) b) b) b)) (Eq.refl (op (op b b) b)))))
  have e14 : (op (op (op a b) a) b) = (op (op (op b b) b) b) := hinjR b _ _ ((congrArg (op (op (op (op a b) a) b)) (Eq.refl b)).trans (e12.trans (congrArg (op (op (op (op b b) b) b)) (Eq.refl b))))
  have e16 : (op (op a b) a) = (op (op b b) b) := hinjR b _ _ ((congrArg (op (op (op a b) a)) (Eq.refl b)).trans (e14.trans (congrArg (op (op (op b b) b)) (Eq.refl b))))
  have e17 : (op (op (op (op (op b b) b) b) b) (op (op a b) a)) = (op (op (op (op (op b b) b) b) b) (op (op b b) b)) := congrArg (op (op (op (op (op b b) b) b) b)) e16
  have e18 : (op (op (op (op (op (op a b) a) b) b) (op (op a b) a)) b) = (op (op (op (op (op (op b b) b) b) b) (op (op b b) b)) b) := congrArg (fun t => op t b) (e10.trans e17)
  exact ((e1.trans e18).trans e7.symm)
