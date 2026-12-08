import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*(y*y))*(y*((z*y)*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:09:48.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 23166, "merges": 23120, "passes": 3, "seconds": 3.03}; 25 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x (op y y)) (op y (op (op z y) y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e23 : a = (op b (op (op a (op b b)) (op b (op (op b b) b)))) := h a b b
  have e22 : a = (op b (op (op a (op b b)) (op b (op (op a b) b)))) := h a b a
  have e20810 : (op (op a (op b b)) (op b (op (op a b) b))) = (op (op a (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op b (op (op a b) b)))) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (fun t => op t (op (op a (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e43 : a = (op b (op (op a (op b b)) (op b (op (op (op (op b b) b) b) b)))) := h a b (op (op b b) b)
  have e20790 : (op (op a (op b b)) (op b (op (op a b) b))) = (op (op a (op b b)) (op b (op (op (op (op b b) b) b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op b (op (op a b) b)))) (Eq.refl b)).trans ((e22.symm.trans e43).trans (congrArg (fun t => op t (op (op a (op b b)) (op b (op (op (op (op b b) b) b) b)))) (Eq.refl b))))
  have e4379 : (op a (op b b)) = (op b (op (op (op a (op b b)) (op b b)) (op b (op (op b b) b)))) := h (op a (op b b)) b b
  have e4378 : (op a (op b b)) = (op b (op (op (op a (op b b)) (op b b)) (op b (op (op a b) b)))) := h (op a (op b b)) b a
  have e16644 : (op (op (op a (op b b)) (op b b)) (op b (op (op a b) b))) = (op (op (op a (op b b)) (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op a (op b b)) (op b b)) (op b (op (op a b) b)))) (Eq.refl b)).trans ((e4378.symm.trans e4379).trans (congrArg (fun t => op t (op (op (op a (op b b)) (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10274 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op a (op b b)) (op b b))))) := h (op (op b b) b) (op b b) a
  have e11005 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op a (op b b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10274.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op a (op b b)) (op b b))))) (Eq.refl (op b b)))))
  have e10275 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op b (op b b)) (op b b))))) := h (op (op b b) b) (op b b) b
  have e11004 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op b (op b b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10275.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op b (op b b)) (op b b))))) (Eq.refl (op b b)))))
  have e21188 : (op (op b b) (op (op a (op b b)) (op b b))) = (op (op b b) (op (op b (op b b)) (op b b))) := hinjL (op (op (op b b) b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op (op b b) (op (op a (op b b)) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op b b))))).trans ((e11005.symm.trans e11004).trans (congrArg (fun t => op t (op (op b b) (op (op b (op b b)) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op b b)))))))
  have e21650 : (op (op a (op b b)) (op b b)) = (op (op b (op b b)) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op b b))) (Eq.refl (op b b))).trans (e21188.trans (congrArg (fun t => op t (op (op b (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e10186 : (op (op b b) b) = (op b (op (op (op (op b b) b) (op b b)) (op b (op (op a b) b)))) := h (op (op b b) b) b a
  have e10207 : (op (op b b) b) = (op b (op (op (op (op b b) b) (op b b)) (op b (op (op (op (op b b) b) b) b)))) := h (op (op b b) b) b (op (op b b) b)
  have e11069 : (op (op (op (op b b) b) (op b b)) (op b (op (op a b) b))) = (op (op (op (op b b) b) (op b b)) (op b (op (op (op (op b b) b) b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op a b) b)))) (Eq.refl b)).trans ((e10186.symm.trans e10207).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op (op (op b b) b) b) b)))) (Eq.refl b))))
  have e21252 : (op b (op (op a b) b)) = (op b (op (op (op (op b b) b) b) b)) := hinjL (op (op (op b b) b) (op b b)) _ _ ((congrArg (fun t => op t (op b (op (op a b) b))) (Eq.refl (op (op (op b b) b) (op b b)))).trans (e11069.trans (congrArg (fun t => op t (op b (op (op (op (op b b) b) b) b))) (Eq.refl (op (op (op b b) b) (op b b))))))
  have e21651 : (op (op (op b (op b b)) (op b b)) (op b (op (op (op (op b b) b) b) b))) = (op (op (op a (op b b)) (op b b)) (op b (op (op a b) b))) := congr (congrArg op e21650.symm) e21252.symm
  have e6335 : (op b (op b b)) = (op b (op (op (op b (op b b)) (op b b)) (op b (op (op (op (op b b) b) b) b)))) := h (op b (op b b)) b (op (op b b) b)
  have e14772 : (op b b) = (op (op (op b (op b b)) (op b b)) (op b (op (op (op (op b b) b) b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6335.trans (congrArg (fun t => op t (op (op (op b (op b b)) (op b b)) (op b (op (op (op (op b b) b) b) b)))) (Eq.refl b))))
  have e21652 : (op b (op (op (op a (op b b)) (op b b)) (op b (op (op b b) b)))) = (op b (op b b)) := congrArg (op b) ((e16644.symm.trans e21651.symm).trans e14772.symm)
  have e21781 : (op (op a (op b b)) (op b (op (op (op (op b b) b) b) b))) = (op (op b (op b b)) (op b (op (op (op (op b b) b) b) b))) := congrArg (fun t => op t (op b (op (op (op (op b b) b) b) b))) (e4379.trans e21652)
  have e21782 : (op b (op (op a (op b b)) (op b (op (op b b) b)))) = (op b (op (op b (op b b)) (op b (op (op (op (op b b) b) b) b)))) := congrArg (op b) ((e20810.symm.trans e20790).trans e21781)
  have e527 : b = (op b (op (op b (op b b)) (op b (op (op (op (op b b) b) b) b)))) := h b b (op (op b b) b)
  exact ((e23.trans e21782).trans e527.symm)
