import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = y*((x*(y*y))*(y*((y*z)*y)))`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:10:16.
Method: onto translations (L) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 23166, "merges": 23121, "passes": 3, "seconds": 3.11}; 23 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op y (op (op x (op y y)) (op y (op (op y z) y))))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjL : ∀ (p0 s t : M), op p0 s = op p0 t → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := op p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e9811 : (op (op b b) a) = (op (op b b) (op (op (op (op b b) a) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b))))) := h (op (op b b) a) (op b b) (op (op b b) b)
  have e11447 : a = (op (op (op (op b b) a) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t a) (Eq.refl (op b b))).trans (e9811.trans (congrArg (fun t => op t (op (op (op (op b b) a) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b))))) (Eq.refl (op b b)))))
  have e10187 : (op (op b b) b) = (op b (op (op (op (op b b) b) (op b b)) (op b (op (op b b) b)))) := h (op (op b b) b) b b
  have e10186 : (op (op b b) b) = (op b (op (op (op (op b b) b) (op b b)) (op b (op (op b a) b)))) := h (op (op b b) b) b a
  have e11089 : (op (op (op (op b b) b) (op b b)) (op b (op (op b a) b))) = (op (op (op (op b b) b) (op b b)) (op b (op (op b b) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op b a) b)))) (Eq.refl b)).trans ((e10186.symm.trans e10187).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10207 : (op (op b b) b) = (op b (op (op (op (op b b) b) (op b b)) (op b (op (op b (op (op b b) b)) b)))) := h (op (op b b) b) b (op (op b b) b)
  have e11069 : (op (op (op (op b b) b) (op b b)) (op b (op (op b a) b))) = (op (op (op (op b b) b) (op b b)) (op b (op (op b (op (op b b) b)) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op b a) b)))) (Eq.refl b)).trans ((e10186.symm.trans e10207).trans (congrArg (fun t => op t (op (op (op (op b b) b) (op b b)) (op b (op (op b (op (op b b) b)) b)))) (Eq.refl b))))
  have e10274 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) a) (op b b))))) := h (op (op b b) b) (op b b) a
  have e11005 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) a) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10274.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) a) (op b b))))) (Eq.refl (op b b)))))
  have e10275 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) b) (op b b))))) := h (op (op b b) b) (op b b) b
  have e11004 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) b) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10275.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) b) (op b b))))) (Eq.refl (op b b)))))
  have e21188 : (op (op b b) (op (op (op b b) a) (op b b))) = (op (op b b) (op (op (op b b) b) (op b b))) := hinjL (op (op (op b b) b) (op (op b b) (op b b))) _ _ ((congrArg (fun t => op t (op (op b b) (op (op (op b b) a) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op b b))))).trans ((e11005.symm.trans e11004).trans (congrArg (fun t => op t (op (op b b) (op (op (op b b) b) (op b b)))) (Eq.refl (op (op (op b b) b) (op (op b b) (op b b)))))))
  have e21652 : (op (op (op b b) a) (op b b)) = (op (op (op b b) b) (op b b)) := hinjL (op b b) _ _ ((congrArg (fun t => op t (op (op (op b b) a) (op b b))) (Eq.refl (op b b))).trans (e21188.trans (congrArg (fun t => op t (op (op (op b b) b) (op b b))) (Eq.refl (op b b)))))
  have e21252 : (op b (op (op b a) b)) = (op b (op (op b (op (op b b) b)) b)) := hinjL (op (op (op b b) b) (op b b)) _ _ ((congrArg (fun t => op t (op b (op (op b a) b))) (Eq.refl (op (op (op b b) b) (op b b)))).trans (e11069.trans (congrArg (fun t => op t (op b (op (op b (op (op b b) b)) b))) (Eq.refl (op (op (op b b) b) (op b b))))))
  have e21653 : (op (op (op (op b b) b) (op b b)) (op b (op (op b (op (op b b) b)) b))) = (op (op (op (op b b) a) (op b b)) (op b (op (op b a) b))) := congr (congrArg op e21652.symm) e21252.symm
  have e9702 : (op (op b b) a) = (op b (op (op (op (op b b) a) (op b b)) (op b (op (op b a) b)))) := h (op (op b b) a) b a
  have e9723 : (op (op b b) a) = (op b (op (op (op (op b b) a) (op b b)) (op b (op (op b (op (op b b) b)) b)))) := h (op (op b b) a) b (op (op b b) b)
  have e11532 : (op (op (op (op b b) a) (op b b)) (op b (op (op b a) b))) = (op (op (op (op b b) a) (op b b)) (op b (op (op b (op (op b b) b)) b))) := hinjL b _ _ ((congrArg (fun t => op t (op (op (op (op b b) a) (op b b)) (op b (op (op b a) b)))) (Eq.refl b)).trans ((e9702.symm.trans e9723).trans (congrArg (fun t => op t (op (op (op (op b b) a) (op b b)) (op b (op (op b (op (op b b) b)) b)))) (Eq.refl b))))
  have e21654 : (op b (op (op (op (op b b) b) (op b b)) (op b (op (op b b) b)))) = (op b (op (op (op (op b b) a) (op b b)) (op b (op (op b (op (op b b) b)) b)))) := congrArg (op b) (((e11089.symm.trans e11069).trans e21653).trans e11532)
  have e21687 : (op (op (op b b) b) (op (op b b) (op b b))) = (op (op (op b b) a) (op (op b b) (op b b))) := congrArg (fun t => op t (op (op b b) (op b b))) ((e10187.trans e21654).trans e9723.symm)
  have e21688 : (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b)))) = (op (op (op (op b b) a) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b)))) := congrArg (fun t => op t (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b)))) e21687
  have e10295 : (op (op b b) b) = (op (op b b) (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b))))) := h (op (op b b) b) (op b b) (op (op b b) b)
  have e10984 : b = (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b)))) := hinjL (op b b) _ _ ((congrArg (fun t => op t b) (Eq.refl (op b b))).trans (e10295.trans (congrArg (fun t => op t (op (op (op (op b b) b) (op (op b b) (op b b))) (op (op b b) (op (op (op b b) (op (op b b) b)) (op b b))))) (Eq.refl (op b b)))))
  exact ((e11447.trans e21688.symm).trans e10984.symm)
