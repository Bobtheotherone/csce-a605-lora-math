import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(((x*(y*y))*y)*(y*(z*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:04:51.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 558, "merges": 557, "passes": 3, "seconds": 0.01}; 25 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op (op x (op y y)) y) (op y (op z y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e155 : (op b a) = (op b (op (op (op (op b a) (op b b)) b) (op b (op (op b b) b)))) := h (op b a) b (op b b)
  have e267 : a = (op (op (op (op b a) (op b b)) b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e155.trans (congrArg (fun t => op t (op (op (op (op b a) (op b b)) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e210 : (op b b) = (op (op b b) (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op a (op b b))))) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op b b) (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b a) (op b b))))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op a (op b b)))) = (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (fun t => op t (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b a) (op b b))))) (Eq.refl (op b b)))))
  have e401 : (op (op b b) (op a (op b b))) = (op (op b b) (op (op b a) (op b b))) := hinjL (op (op (op b b) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b)))).trans (e217.trans (congrArg (fun t => op t (op (op b b) (op (op b a) (op b b)))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b))))))
  have e476 : (op a (op b b)) = (op (op b a) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op b b))).trans (e401.trans (congrArg (fun t => op t (op (op b a) (op b b))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op b b) (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op a (op b b)))) = (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op (op b b) (op (op b b) (op b b))) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) (op a (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op (op b b) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b b)))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b)))).trans (e216.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b))))))
  have e430 : (op a (op b b)) = (op (op b b) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b b))) (Eq.refl (op b b))).trans (e400.trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e6 : a = (op b (op (op (op a (op b b)) b) (op b (op a b)))) := h a b a
  have e7 : a = (op b (op (op (op a (op b b)) b) (op b (op b b)))) := h a b b
  have e394 : (op (op (op a (op b b)) b) (op b (op a b))) = (op (op (op a (op b b)) b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op a (op b b)) b) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op (op (op a (op b b)) b) (op b (op b b)))) (Eq.refl b))))
  have e11 : a = (op b (op (op (op a (op b b)) b) (op b (op (op b b) b)))) := h a b (op b b)
  have e390 : (op (op (op a (op b b)) b) (op b (op a b))) = (op (op (op a (op b b)) b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op a (op b b)) b) (op b (op a b)))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op (op (op a (op b b)) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e431 : (op (op a (op b b)) b) = (op (op (op b b) (op b b)) b) := congrArg (fun t => op t b) e430
  have e432 : (op (op (op a (op b b)) b) (op b (op (op b b) b))) = (op (op (op (op b b) (op b b)) b) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) e431
  have e191 : (op b b) = (op b (op (op (op (op b b) (op b b)) b) (op b (op (op b b) b)))) := h (op b b) b (op b b)
  have e236 : b = (op (op (op (op b b) (op b b)) b) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e191.trans (congrArg (fun t => op t (op (op (op (op b b) (op b b)) b) (op b (op (op b b) b)))) (Eq.refl b))))
  have e433 : (op b (op (op (op a (op b b)) b) (op b (op b b)))) = (op b b) := congrArg (op b) (((e394.symm.trans e390).trans e432).trans e236.symm)
  have e452 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op (e433.symm.trans e7.symm)) (e433.symm.trans e7.symm)
  have e477 : (op (op (op b a) (op b b)) b) = (op (op a a) b) := congrArg (fun t => op t b) ((e476.symm.trans e430).trans e452)
  have e453 : (op (op a (op b b)) b) = (op (op a a) b) := congrArg (fun t => op t b) (e430.trans e452)
  have e478 : (op (op (op (op b a) (op b b)) b) (op b (op (op b b) b))) = (op (op (op a (op b b)) b) (op b (op (op b b) b))) := congrArg (fun t => op t (op b (op (op b b) b))) (e477.trans e453.symm)
  exact (((e267.trans e478).trans e432).trans e236.symm)
