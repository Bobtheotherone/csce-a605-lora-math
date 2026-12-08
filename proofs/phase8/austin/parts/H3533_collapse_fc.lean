import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (y*y)*((x*y)*(z*(y*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:29.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 490, "merges": 489, "passes": 2, "seconds": 0.02}; 14 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op y y) (op (op x y) (op z (op y y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op (op p0 p0) s = op (op p0 p0) t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op (op p0 p0))).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op (op b b) (op (op a b) (op b (op b b)))) := h a b b
  have e6 : a = (op (op b b) (op (op a b) (op a (op b b)))) := h a b a
  have e390 : (op (op a b) (op a (op b b))) = (op (op a b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl (op b b))).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op (op a b) (op b (op b b)))) (Eq.refl (op b b)))))
  have e11 : a = (op (op b b) (op (op a b) (op (op b b) (op b b)))) := h a b (op b b)
  have e386 : (op (op a b) (op a (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl (op b b))).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) := h (op b b) (op b b) a
  have e213 : (op b b) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op a b)
  have e218 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e213).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op b b))))))
  have e398 : (op a (op (op b b) (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e218.trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op (op b b) (op b b))))))
  have e396 : (op a (op (op b b) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e399 : (op (op b b) (op (op a b) (op b (op b b)))) = (op (op b b) (op (op b b) (op (op b b) (op b b)))) := congrArg (op (op b b)) (((e390.symm.trans e386).trans e398.symm).trans e396)
  have e47 : b = (op (op b b) (op (op b b) (op (op b b) (op b b)))) := h b b (op b b)
  exact ((e7.trans e399).trans e47.symm)
