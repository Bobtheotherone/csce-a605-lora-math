import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((y*z)*(((y*y)*(x*x))*y))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:00.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 538, "merges": 525, "passes": 2, "seconds": 0.0}; 16 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op y z) (op (op (op y y) (op x x)) y)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op (op (op b b) (op (op (op b b) (op a a)) b)) b) := h a b b
  have e6 : a = (op (op (op b a) (op (op (op b b) (op a a)) b)) b) := h a b a
  have e394 : (op (op b a) (op (op (op b b) (op a a)) b)) = (op (op b b) (op (op (op b b) (op a a)) b)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op (op b b) (op a a)) b))) (Eq.refl b)).trans ((e6.symm.trans e7).trans (congrArg (op (op (op b b) (op (op (op b b) (op a a)) b))) (Eq.refl b))))
  have e11 : a = (op (op (op b (op b b)) (op (op (op b b) (op a a)) b)) b) := h a b (op b b)
  have e390 : (op (op b a) (op (op (op b b) (op a a)) b)) = (op (op b (op b b)) (op (op (op b b) (op a a)) b)) := hinjR b _ _ ((congrArg (op (op (op b a) (op (op (op b b) (op a a)) b))) (Eq.refl b)).trans ((e6.symm.trans e11).trans (congrArg (op (op (op b (op b b)) (op (op (op b b) (op a a)) b))) (Eq.refl b))))
  have e210 : (op b b) = (op (op (op (op b b) a) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e212 : (op b b) = (op (op (op (op b b) (op a a)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) (op a a)
  have e219 : (op (op (op b b) a) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) = (op (op (op b b) (op a a)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e212).trans (congrArg (op (op (op (op b b) (op a a)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e403 : (op (op b b) a) = (op (op b b) (op a a)) := hinjR (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))).trans (e219.trans (congrArg (op (op (op b b) (op a a))) (Eq.refl (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))))))
  have e215 : (op b b) = (op (op (op (op b b) (op b b)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op b b) a) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) = (op (op (op b b) (op b b)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op b b) (op b b)) (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)))).trans (e216.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))))))
  have e404 : (op (op (op b b) (op a a)) b) = (op (op (op b b) (op b b)) b) := congrArg (fun t => op t b) (e403.symm.trans e400)
  have e405 : (op (op b (op b b)) (op (op (op b b) (op a a)) b)) = (op (op b (op b b)) (op (op (op b b) (op b b)) b)) := congrArg (op (op b (op b b))) e404
  have e406 : (op (op (op b b) (op (op (op b b) (op a a)) b)) b) = (op (op (op b (op b b)) (op (op (op b b) (op b b)) b)) b) := congrArg (fun t => op t b) ((e394.symm.trans e390).trans e405)
  have e47 : b = (op (op (op b (op b b)) (op (op (op b b) (op b b)) b)) b) := h b b (op b b)
  exact ((e7.trans e406).trans e47.symm)
