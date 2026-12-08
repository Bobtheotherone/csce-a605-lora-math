import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*z)*y)*(y*(x*x)))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:29.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 526, "merges": 518, "passes": 3, "seconds": 0.01}; 17 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y z) y) (op y (op x x))) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op (op (op (op b b) b) (op b b)) (op (op b b) (op a a))) (op b b)) := h a (op b b) b
  have e30 : a = (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op a a))) (op b b)) := h a (op b b) a
  have e374 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op a a))) = (op (op (op (op b b) b) (op b b)) (op (op b b) (op a a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op a a)))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op b b) b) (op b b)) (op (op b b) (op a a)))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op a a))) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op a a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op a a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op a a)))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op a a)))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) a
  have e212 : (op b b) = (op (op (op (op (op b b) (op a a)) (op b b)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) (op a a)
  have e219 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op (op b b) (op b b)))) = (op (op (op (op b b) (op a a)) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e212).trans (congrArg (op (op (op (op (op b b) (op a a)) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e403 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op a a)) (op b b)) := hinjR (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e219.trans (congrArg (op (op (op (op b b) (op a a)) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e433 : (op (op b b) a) = (op (op b b) (op a a)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e403.trans (congrArg (op (op (op b b) (op a a))) (Eq.refl (op b b)))))
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op (op b b) (op b b)))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e430 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e400.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e434 : (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op a a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := congrArg (op (op (op (op b b) (op b b)) (op b b))) (e433.symm.trans e430)
  have e435 : (op (op (op (op (op b b) b) (op b b)) (op (op b b) (op a a))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((e374.symm.trans e370).trans e434)
  have e71 : b = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := h b (op b b) (op b b)
  exact ((e31.trans e435).trans e71.symm)
