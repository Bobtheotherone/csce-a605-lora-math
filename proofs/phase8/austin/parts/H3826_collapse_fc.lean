import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(y*((x*y)*(z*(y*(w*y)))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:19:38.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 0, "universe": 2, "instances": 16, "truncated": false, "nodes": 66, "merges": 60, "passes": 5, "seconds": 0.0}; 21 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z w : M, x = (op y (op y (op (op x y) (op z (op y (op w y))))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q q).symm⟩)
  have e5 : a = (op b (op b (op (op a b) (op a (op b (op b b)))))) := h a b a b
  have e4 : a = (op b (op b (op (op a b) (op a (op b (op a b)))))) := h a b a a
  have e24 : (op b (op (op a b) (op a (op b (op a b))))) = (op b (op (op a b) (op a (op b (op b b))))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op b (op a b)))))) (Eq.refl b)).trans ((e4.symm.trans e5).trans (congrArg (fun t => op t (op b (op (op a b) (op a (op b (op b b)))))) (Eq.refl b))))
  have e36 : (op (op a b) (op a (op b (op a b)))) = (op (op a b) (op a (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b (op a b))))) (Eq.refl b)).trans (e24.trans (congrArg (fun t => op t (op (op a b) (op a (op b (op b b))))) (Eq.refl b))))
  have e7 : a = (op b (op b (op (op a b) (op b (op b (op b b)))))) := h a b b b
  have e22 : (op b (op (op a b) (op a (op b (op a b))))) = (op b (op (op a b) (op b (op b (op b b))))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op b (op a b)))))) (Eq.refl b)).trans ((e4.symm.trans e7).trans (congrArg (fun t => op t (op b (op (op a b) (op b (op b (op b b)))))) (Eq.refl b))))
  have e34 : (op (op a b) (op a (op b (op a b)))) = (op (op a b) (op b (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b (op a b))))) (Eq.refl b)).trans (e22.trans (congrArg (fun t => op t (op (op a b) (op b (op b (op b b))))) (Eq.refl b))))
  have e12 : b = (op b (op b (op (op b b) (op a (op b (op a b)))))) := h b b a a
  have e14 : b = (op b (op b (op (op b b) (op b (op b (op a b)))))) := h b b b a
  have e17 : (op b (op (op b b) (op a (op b (op a b))))) = (op b (op (op b b) (op b (op b (op a b))))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op b b) (op a (op b (op a b)))))) (Eq.refl b)).trans ((e12.symm.trans e14).trans (congrArg (fun t => op t (op b (op (op b b) (op b (op b (op a b)))))) (Eq.refl b))))
  have e29 : (op (op b b) (op a (op b (op a b)))) = (op (op b b) (op b (op b (op a b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b (op a b))))) (Eq.refl b)).trans (e17.trans (congrArg (fun t => op t (op (op b b) (op b (op b (op a b))))) (Eq.refl b))))
  have e41 : (op a (op b (op a b))) = (op b (op b (op a b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b (op a b)))) (Eq.refl (op b b))).trans (e29.trans (congrArg (fun t => op t (op b (op b (op a b)))) (Eq.refl (op b b)))))
  have e15 : b = (op b (op b (op (op b b) (op b (op b (op b b)))))) := h b b b b
  have e16 : (op b (op (op b b) (op a (op b (op a b))))) = (op b (op (op b b) (op b (op b (op b b))))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op b b) (op a (op b (op a b)))))) (Eq.refl b)).trans ((e12.symm.trans e15).trans (congrArg (fun t => op t (op b (op (op b b) (op b (op b (op b b)))))) (Eq.refl b))))
  have e28 : (op (op b b) (op a (op b (op a b)))) = (op (op b b) (op b (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b b) (op a (op b (op a b))))) (Eq.refl b)).trans (e16.trans (congrArg (fun t => op t (op (op b b) (op b (op b (op b b))))) (Eq.refl b))))
  have e40 : (op a (op b (op a b))) = (op b (op b (op b b))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op a (op b (op a b)))) (Eq.refl (op b b))).trans (e28.trans (congrArg (fun t => op t (op b (op b (op b b)))) (Eq.refl (op b b)))))
  have e46 : (op b (op a b)) = (op b (op b b)) := hinjL b _ _ ((congrArg (fun t => op t (op b (op a b))) (Eq.refl b)).trans ((e41.symm.trans e40).trans (congrArg (fun t => op t (op b (op b b))) (Eq.refl b))))
  have e48 : (op a b) = (op b b) := hinjL b _ _ ((congrArg (fun t => op t (op a b)) (Eq.refl b)).trans (e46.trans (congrArg (fun t => op t (op b b)) (Eq.refl b))))
  have e49 : (op (op a b) (op b (op b (op b b)))) = (op (op b b) (op b (op b (op b b)))) := congrArg (fun t => op t (op b (op b (op b b)))) e48
  have e50 : (op b (op (op a b) (op a (op b (op b b))))) = (op b (op (op b b) (op b (op b (op b b))))) := congrArg (op b) ((e36.symm.trans e34).trans e49)
  have e51 : (op b (op b (op (op a b) (op a (op b (op b b)))))) = (op b (op b (op (op b b) (op b (op b (op b b)))))) := congrArg (op b) e50
  exact ((e5.trans e51).trans e15.symm)
