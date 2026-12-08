import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*y)*((z*(y*y))*y))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:11.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22702, "merges": 22658, "passes": 2, "seconds": 0.56}; 22 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x y) (op (op z (op y y)) y)))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e111 : a = (op (op b b) (op (op a (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) := h a (op b b) b
  have e110 : a = (op (op b b) (op (op a (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) := h a (op b b) a
  have e20726 : (op (op a (op b b)) (op (op a (op (op b b) (op b b))) (op b b))) = (op (op a (op b b)) (op (op b (op (op b b) (op b b))) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e110.symm.trans e111).trans (congrArg (fun t => op t (op (op a (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e131 : a = (op (op b b) (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := h a (op b b) (op (op b b) b)
  have e20706 : (op (op a (op b b)) (op (op a (op (op b b) (op b b))) (op b b))) = (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) (op (op a (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e110.symm.trans e131).trans (congrArg (fun t => op t (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e4379 : (op a (op b b)) = (op b (op (op (op a (op b b)) b) (op (op b (op b b)) b))) := h (op a (op b b)) b b
  have e4378 : (op a (op b b)) = (op b (op (op (op a (op b b)) b) (op (op a (op b b)) b))) := h (op a (op b b)) b a
  have e16644 : (op (op (op a (op b b)) b) (op (op a (op b b)) b)) = (op (op (op a (op b b)) b) (op (op b (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op a (op b b)) b) (op (op a (op b b)) b))) (Eq.refl b)).trans ((e4378.symm.trans e4379).trans (congrArg (fun t => op t (op (op (op a (op b b)) b) (op (op b (op b b)) b))) (Eq.refl b))))
  have e10186 : (op (op b b) b) = (op b (op (op (op (op b b) b) b) (op (op a (op b b)) b))) := h (op (op b b) b) b a
  have e10187 : (op (op b b) b) = (op b (op (op (op (op b b) b) b) (op (op b (op b b)) b))) := h (op (op b b) b) b b
  have e11089 : (op (op (op (op b b) b) b) (op (op a (op b b)) b)) = (op (op (op (op b b) b) b) (op (op b (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op a (op b b)) b))) (Eq.refl b)).trans ((e10186.symm.trans e10187).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op b (op b b)) b))) (Eq.refl b))))
  have e21272 : (op (op a (op b b)) b) = (op (op b (op b b)) b) := hinjL (op (op (op b b) b) b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) b)) (Eq.refl (op (op (op b b) b) b))).trans (e11089.trans (congrArg (fun t => op t (op (op b (op b b)) b)) (Eq.refl (op (op (op b b) b) b)))))
  have e10207 : (op (op b b) b) = (op b (op (op (op (op b b) b) b) (op (op (op (op b b) b) (op b b)) b))) := h (op (op b b) b) b (op (op b b) b)
  have e11069 : (op (op (op (op b b) b) b) (op (op a (op b b)) b)) = (op (op (op (op b b) b) b) (op (op (op (op b b) b) (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op a (op b b)) b))) (Eq.refl b)).trans ((e10186.symm.trans e10207).trans (congrArg (fun t => op t (op (op (op (op b b) b) b) (op (op (op (op b b) b) (op b b)) b))) (Eq.refl b))))
  have e21252 : (op (op a (op b b)) b) = (op (op (op (op b b) b) (op b b)) b) := hinjL (op (op (op b b) b) b) _ _ ((congrArg (fun t => op t (op (op a (op b b)) b)) (Eq.refl (op (op (op b b) b) b))).trans (e11069.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) b)) (Eq.refl (op (op (op b b) b) b)))))
  have e21273 : (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b)) = (op (op (op a (op b b)) b) (op (op a (op b b)) b)) := congr (congrArg op e21272.symm) e21252.symm
  have e6335 : (op b (op b b)) = (op b (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) := h (op b (op b b)) b (op (op b b) b)
  have e14772 : (op b b) = (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b)) := hinjL b _ _ ((congrArg (fun t => op t (op b b)) (Eq.refl b)).trans (e6335.trans (congrArg (fun t => op t (op (op (op b (op b b)) b) (op (op (op (op b b) b) (op b b)) b))) (Eq.refl b))))
  have e21274 : (op b (op (op (op a (op b b)) b) (op (op b (op b b)) b))) = (op b (op b b)) := congrArg (op b) ((e16644.symm.trans e21273.symm).trans e14772.symm)
  have e21393 : (op (op a (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) = (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) := congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b))) (e4379.trans e21274)
  have e21394 : (op (op b b) (op (op a (op b b)) (op (op b (op (op b b) (op b b))) (op b b)))) = (op (op b b) (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := congrArg (op (op b b)) ((e20726.symm.trans e20706).trans e21393)
  have e615 : b = (op (op b b) (op (op b (op b b)) (op (op (op (op b b) b) (op (op b b) (op b b))) (op b b)))) := h b (op b b) (op (op b b) b)
  exact ((e111.trans e21394).trans e615.symm)
