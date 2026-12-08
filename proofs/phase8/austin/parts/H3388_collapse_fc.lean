import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*(z*(y*y)))*(y*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:15.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22700, "merges": 22657, "passes": 2, "seconds": 0.31}; 14 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) (op z (op y y))) (op y x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e4466 : (op a (op b b)) = (op (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op a (op b b)))) (op b b)) := h (op a (op b b)) (op b b) a
  have e16561 : a = (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op a (op b b)))) := hinjR (op b b) _ _ ((congrArg (op a) (Eq.refl (op b b))).trans (e4466.trans (congrArg (op (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op a (op b b))))) (Eq.refl (op b b)))))
  have e10274 : (op (op b b) b) = (op (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) a
  have e10295 : (op (op b b) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) (op (op b b) b)
  have e10984 : (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op (op b b) b))) = (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op (op b b) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b))).trans ((e10274.symm.trans e10295).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e21168 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) := hinjR (op (op b b) (op (op b b) b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op (op b b) b)))).trans (e10984.trans (congrArg (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op (op b b) b))))))
  have e10186 : (op (op b b) b) = (op (op (op (op b b) (op a (op b b))) (op b (op (op b b) b))) b) := h (op (op b b) b) b a
  have e11089 : (op b b) = (op (op (op b b) (op a (op b b))) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10186.trans (congrArg (op (op (op (op b b) (op a (op b b))) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10187 : (op (op b b) b) = (op (op (op (op b b) (op b (op b b))) (op b (op (op b b) b))) b) := h (op (op b b) b) b b
  have e11088 : (op b b) = (op (op (op b b) (op b (op b b))) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10187.trans (congrArg (op (op (op (op b b) (op b (op b b))) (op b (op (op b b) b)))) (Eq.refl b))))
  have e21272 : (op (op b b) (op a (op b b))) = (op (op b b) (op b (op b b))) := hinjR (op b (op (op b b) b)) _ _ ((congrArg (op (op (op b b) (op a (op b b)))) (Eq.refl (op b (op (op b b) b)))).trans ((e11089.symm.trans e11088).trans (congrArg (op (op (op b b) (op b (op b b)))) (Eq.refl (op b (op (op b b) b))))))
  have e21273 : (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op b (op b b)))) = (op (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) (op (op b b) (op a (op b b)))) := congr (congrArg op e21168.symm) e21272.symm
  have e6423 : (op b (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op b (op b b)))) (op b b)) := h (op b (op b b)) (op b b) (op (op b b) b)
  have e14688 : b = (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op b (op b b)))) := hinjR (op b b) _ _ ((congrArg (op b) (Eq.refl (op b b))).trans (e6423.trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) (op (op b b) (op b (op b b))))) (Eq.refl (op b b)))))
  exact ((e16561.trans e21273.symm).trans e14688.symm)
