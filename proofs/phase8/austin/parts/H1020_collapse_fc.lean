import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*(y*x))*(z*(y*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:21.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22652, "merges": 22651, "passes": 2, "seconds": 0.95}; 19 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x (op y x)) (op z (op y y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e23 : a = (op b (op (op a (op b a)) (op b (op b b)))) := h a b b
  have e22 : a = (op b (op (op a (op b a)) (op a (op b b)))) := h a b a
  have e20811 : (op (op a (op b a)) (op a (op b b))) = (op (op a (op b a)) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b a)) (op a (op b b)))) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (fun t => op t (op (op a (op b a)) (op b (op b b)))) (Eq.refl b))))
  have e27 : a = (op b (op (op a (op b a)) (op (op b b) (op b b)))) := h a b (op b b)
  have e20807 : (op (op a (op b a)) (op a (op b b))) = (op (op a (op b a)) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a (op b a)) (op a (op b b)))) (Eq.refl b)).trans ((e22.symm.trans e27).trans (congrArg (fun t => op t (op (op a (op b a)) (op (op b b) (op b b)))) (Eq.refl b))))
  have e10274 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op a (op (op b b) (op b b))))) := h (op (op b b) b) (op b b) a
  have e11005 : b = (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op a (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10274.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op a (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e10282 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op a (op b a)) (op (op b b) (op b b))))) := h (op (op b b) b) (op b b) (op a (op b a))
  have e10997 : b = (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op a (op b a)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10282.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op a (op b a)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e21444 : (op a (op (op b b) (op b b))) = (op (op a (op b a)) (op (op b b) (op b b))) := hinjL (op (op (op b b) b) (op (op b b) (op (op b b) b))) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op (op b b) b))))).trans ((e11005.symm.trans e10997).trans (congrArg (fun t => op t (op (op a (op b a)) (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op (op b b) b)))))))
  have e10287 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op b (op b b)) (op (op b b) (op b b))))) := h (op (op b b) b) (op b b) (op b (op b b))
  have e10992 : b = (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op b (op b b)) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10287.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op (op b b) b))) (op (op b (op b b)) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e21440 : (op a (op (op b b) (op b b))) = (op (op b (op b b)) (op (op b b) (op b b))) := hinjL (op (op (op b b) b) (op (op b b) (op (op b b) b))) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op (op b b) b))))).trans ((e11005.symm.trans e10992).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b b) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op (op b b) b)))))))
  have e507 : b = (op b (op (op b (op b b)) (op b (op b b)))) := h b b b
  have e511 : b = (op b (op (op b (op b b)) (op (op b b) (op b b)))) := h b b (op b b)
  have e20344 : (op (op b (op b b)) (op b (op b b))) = (op (op b (op b b)) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op b (op b b)))) (Eq.refl b)).trans ((e507.symm.trans e511).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op b b) (op b b)))) (Eq.refl b))))
  have e527 : b = (op b (op (op b (op b b)) (op (op (op b b) b) (op b b)))) := h b b (op (op b b) b)
  have e20328 : (op (op b (op b b)) (op b (op b b))) = (op (op b (op b b)) (op (op (op b b) b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op b (op b b)) (op b (op b b)))) (Eq.refl b)).trans ((e507.symm.trans e527).trans (congrArg (fun t => op t (op (op b (op b b)) (op (op (op b b) b) (op b b)))) (Eq.refl b))))
  have e21446 : (op b (op (op a (op b a)) (op b (op b b)))) = (op b (op (op b (op b b)) (op (op (op b b) b) (op b b)))) := congrArg (op b) (((((e20811.symm.trans e20807).trans e21444.symm).trans e21440).trans e20344.symm).trans e20328)
  exact ((e23.trans e21446).trans e527.symm)
