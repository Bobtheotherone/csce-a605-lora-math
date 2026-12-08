import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(((x*x)*y)*((y*y)*(z*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:15:58.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 526, "merges": 517, "passes": 3, "seconds": 0.04}; 24 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op (op x x) y) (op (op y y) (op z y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op b b) (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op b (op b b))))) := h a (op b b) b
  have e30 : a = (op (op b b) (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) := h a (op b b) a
  have e374 : (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) = (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op b (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (fun t => op t (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op b (op b b))))) (Eq.refl (op b b)))))
  have e35 : a = (op (op b b) (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := h a (op b b) (op b b)
  have e370 : (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) = (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (fun t => op t (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e186 : (op b b) = (op b (op (op (op (op b b) (op b b)) b) (op (op b b) (op a b)))) := h (op b b) b a
  have e241 : b = (op (op (op (op b b) (op b b)) b) (op (op b b) (op a b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e186.trans (congrArg (fun t => op t (op (op (op (op b b) (op b b)) b) (op (op b b) (op a b)))) (Eq.refl b))))
  have e187 : (op b b) = (op b (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b)))) := h (op b b) b b
  have e240 : b = (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e187.trans (congrArg (fun t => op t (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e424 : (op (op b b) (op a b)) = (op (op b b) (op b b)) := hinjL (op (op (op b b) (op b b)) b) _ _ ((congrArg (fun t => op t (op (op b b) (op a b))) (Eq.refl (op (op (op b b) (op b b)) b))).trans ((e241.symm.trans e240).trans (congrArg (fun t => op t (op (op b b) (op b b))) (Eq.refl (op (op (op b b) (op b b)) b)))))
  have e210 : (op b b) = (op (op b b) (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) := h (op b b) (op b b) a
  have e212 : (op b b) = (op (op b b) (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op a a) (op b b))))) := h (op b b) (op b b) (op a a)
  have e219 : (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op a a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e212).trans (congrArg (fun t => op t (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op a a) (op b b))))) (Eq.refl (op b b)))))
  have e403 : (op (op (op b b) (op b b)) (op a (op b b))) = (op (op (op b b) (op b b)) (op (op a a) (op b b))) := hinjL (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op b b)))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e219.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a a) (op b b)))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e433 : (op a (op b b)) = (op (op a a) (op b b)) := hinjL (op (op b b) (op a b)) _ _ ((congrArg (fun t => op t (op a (op b b))) e424).trans (e403.trans (congrArg (fun t => op t (op (op a a) (op b b))) e424.symm)))
  have e215 : (op b b) = (op (op b b) (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) (op a (op b b))) = (op (op (op b b) (op b b)) (op (op b b) (op b b))) := hinjL (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op b b)))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e216.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e430 : (op a (op b b)) = (op (op b b) (op b b)) := hinjL (op (op b b) (op a b)) _ _ ((congrArg (fun t => op t (op a (op b b))) e424).trans (e400.trans (congrArg (fun t => op t (op (op b b) (op b b))) e424.symm)))
  have e434 : (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) := congr (congrArg op (e433.symm.trans e430)) e400.symm
  have e66 : b = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) := h b (op b b) a
  have e71 : b = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := h b (op b b) (op b b)
  have e340 : (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op a (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op a (op b b))))) (Eq.refl (op b b))).trans ((e66.symm.trans e71).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e435 : (op (op b b) (op (op (op a a) (op b b)) (op (op (op b b) (op b b)) (op b (op b b))))) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) (op b b)) (op (op b b) (op b b))))) := congrArg (op (op b b)) (((e374.symm.trans e370).trans e434).trans e340)
  exact ((e31.trans e435).trans e71.symm)
