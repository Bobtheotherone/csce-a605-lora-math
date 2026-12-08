import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*(y*((x*y)*(z*(y*y))))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:06.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 706, "merges": 705, "passes": 3, "seconds": 0.01}; 22 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op y (op (op x y) (op z (op y y)))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e150 : (op b a) = (op b (op b (op (op (op b a) b) (op a (op b b))))) := h (op b a) b a
  have e272 : a = (op b (op (op (op b a) b) (op a (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t a) (Eq.refl b)).trans (e150.trans (congrArg (fun t => op t (op b (op (op (op b a) b) (op a (op b b))))) (Eq.refl b))))
  have e6 : a = (op b (op b (op (op a b) (op a (op b b))))) := h a b a
  have e456 : (op b (op (op a b) (op a (op b b)))) = (op (op (op b a) b) (op a (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op b b))))) (Eq.refl b)).trans ((e6.symm.trans e272).trans (congrArg (fun t => op t (op (op (op b a) b) (op a (op b b)))) (Eq.refl b))))
  have e7 : a = (op b (op b (op (op a b) (op b (op b b))))) := h a b b
  have e394 : (op b (op (op a b) (op a (op b b)))) = (op b (op (op a b) (op b (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op b b))))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (fun t => op t (op b (op (op a b) (op b (op b b))))) (Eq.refl b))))
  have e578 : (op (op a b) (op a (op b b))) = (op (op a b) (op b (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl b)).trans (e394.trans (congrArg (fun t => op t (op (op a b) (op b (op b b)))) (Eq.refl b))))
  have e11 : a = (op b (op b (op (op a b) (op (op b b) (op b b))))) := h a b (op b b)
  have e390 : (op b (op (op a b) (op a (op b b)))) = (op b (op (op a b) (op (op b b) (op b b)))) := hinjL b _ _ ((congrArg (fun t => op t (op b (op (op a b) (op a (op b b))))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (fun t => op t (op b (op (op a b) (op (op b b) (op b b))))) (Eq.refl b))))
  have e574 : (op (op a b) (op a (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op a b) (op a (op b b)))) (Eq.refl b)).trans (e390.trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e210 : (op b b) = (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))))) := h (op b b) (op b b) a
  have e213 : (op b b) = (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op a b)
  have e218 : (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) = (op (op b b) (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e213).trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e402 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e218.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op a b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e586 : (op a (op (op b b) (op b b))) = (op (op a b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e402.trans (congrArg (fun t => op t (op (op a b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op b b) (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b)))))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) = (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b)))))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) (op a (op (op b b) (op b b)))) = (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) (op b b)) (op a (op (op b b) (op b b))))) (Eq.refl (op b b))).trans (e216.trans (congrArg (fun t => op t (op (op (op b b) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e584 : (op a (op (op b b) (op b b))) = (op (op b b) (op (op b b) (op b b))) := hinjL (op (op b b) (op b b)) _ _ ((congrArg (fun t => op t (op a (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b)))).trans (e400.trans (congrArg (fun t => op t (op (op b b) (op (op b b) (op b b)))) (Eq.refl (op (op b b) (op b b))))))
  have e587 : (op b (op (op a b) (op b (op b b)))) = (op b (op (op b b) (op (op b b) (op b b)))) := congrArg (op b) (((e578.symm.trans e574).trans e586.symm).trans e584)
  have e588 : (op b (op (op (op b a) b) (op a (op b b)))) = (op b (op b (op (op b b) (op (op b b) (op b b))))) := congrArg (op b) ((e456.symm.trans e394).trans e587)
  have e47 : b = (op b (op b (op (op b b) (op (op b b) (op b b))))) := h b b (op b b)
  exact ((e272.trans e588).trans e47.symm)
