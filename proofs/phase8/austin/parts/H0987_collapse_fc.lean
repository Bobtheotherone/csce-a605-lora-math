import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*y)*(z*(y*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:16.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 490, "merges": 489, "passes": 2, "seconds": 0.03}; 14 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x y) (op z (op y y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op b (op (op a b) (op b (op b b)))) := h a b b
  have e6 : a = (op b (op (op a b) (op a (op b b)))) := h a b a
  have e394 : (op (op a b) (op a (op b b))) = (op (op a b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op (op a b) (op b (op b b)))) (Eq.refl b))))
  have e11 : a = (op b (op (op a b) (op (op b b) (op b b)))) := h a b (op b b)
  have e390 : (op (op a b) (op a (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e210 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) := h (op b b) (op b b) a
  have e213 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op a b)
  have e218 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e213).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e402 : (op a (op (op b b) (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e218.trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op a (op (op b b) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e403 : (op b (op (op a b) (op b (op b b)))) = (op b (op (op b b) (op (op b b) (op b b)))) := congrArg (op b) (((e394.symm.trans e390).trans e402.symm).trans e400)
  have e47 : b = (op b (op (op b b) (op (op b b) (op b b)))) := h b b (op b b)
  exact ((e7.trans e403).trans e47.symm)
