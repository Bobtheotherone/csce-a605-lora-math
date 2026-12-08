import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*y)*((z*w)*(y*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:04:26.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 1296, "truncated": false, "nodes": 2826, "merges": 2825, "passes": 2, "seconds": 0.04}; 11 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z w : M, x = (op y (op (op x y) (op (op z w) (op y y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q q).symm⟩)
  have e907 : (op b a) = (op b (op (op (op b a) b) (op (op b b) (op b b)))) := h (op b a) b b b
  have e1675 : a = (op (op (op b a) b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e907.trans (congrArg (fun t => op t (op (op (op b a) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e1260 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op a a) (op (op b b) (op b b))))) := h (op b b) (op b b) a a
  have e1285 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b a) b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b a) b
  have e1306 : (op (op (op b b) (op b b)) (op (op a a) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b a) b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a a) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e1260.symm.trans e1285).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b a) b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e2570 : (op (op a a) (op (op b b) (op b b))) = (op (op (op b a) b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op (op a a) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e1306.trans (congrArg (fun t => op t (op (op (op b a) b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e1291 : (op b b) = (op (op b b) (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) := h (op b b) (op b b) (op b b) b
  have e1300 : (op (op (op b b) (op b b)) (op (op a a) (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a a) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e1260.symm.trans e1291).trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op (op b b) b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e2564 : (op (op a a) (op (op b b) (op b b))) = (op (op (op b b) b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op (op a a) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e1300.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e1123 : (op b b) = (op b (op (op (op b b) b) (op (op b b) (op b b)))) := h (op b b) b b b
  have e1464 : b = (op (op (op b b) b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t b) (Eq.refl b)).trans (e1123.trans (congrArg (fun t => op t (op (op (op b b) b) (op (op b b) (op b b)))) (Eq.refl b))))
  exact (((e1675.trans e2570.symm).trans e2564).trans e1464.symm)
