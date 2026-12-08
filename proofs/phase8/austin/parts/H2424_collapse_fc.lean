import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*z)*(y*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:15:35.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 490, "merges": 489, "passes": 2, "seconds": 0.01}; 14 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) z) (op y x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op (op (op (op b b) b) (op b a)) b) := h a b b
  have e6 : a = (op (op (op (op b b) a) (op b a)) b) := h a b a
  have e394 : (op (op (op b b) a) (op b a)) = (op (op (op b b) b) (op b a)) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op b a))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (op (op (op (op b b) b) (op b a))) (Eq.refl b))))
  have e11 : a = (op (op (op (op b b) (op b b)) (op b a)) b) := h a b (op b b)
  have e390 : (op (op (op b b) a) (op b a)) = (op (op (op b b) (op b b)) (op b a)) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op b a))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl b))))
  have e210 : (op b b) = (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e401 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b a)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op b b)))).trans (e217.trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op b b)))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e402 : (op (op (op (op b b) b) (op b a)) b) = (op (op (op (op b b) (op b b)) (op b b)) b) := congrArg (fun t => op t b) (((e394.symm.trans e390).trans e401.symm).trans e400)
  have e47 : b = (op (op (op (op b b) (op b b)) (op b b)) b) := h b b (op b b)
  exact ((e7.trans e402).trans e47.symm)
