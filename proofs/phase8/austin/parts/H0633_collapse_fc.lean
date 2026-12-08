import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*y)*z)*(y*x))*y)*(y*y)`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:19.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 706, "merges": 691, "passes": 3, "seconds": 0.01}; 17 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y y) z) (op y x)) y) (op y y))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s (op p0 p0) = op t (op p0 p0) → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p0))).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e7 : a = (op (op (op (op (op b b) b) (op b a)) b) (op b b)) := h a b b
  have e6 : a = (op (op (op (op (op b b) a) (op b a)) b) (op b b)) := h a b a
  have e390 : (op (op (op (op b b) a) (op b a)) b) = (op (op (op (op b b) b) (op b a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b a)) b)) (Eq.refl (op b b))).trans ((e6.symm.trans e7).trans (congrArg (op (op (op (op (op b b) b) (op b a)) b)) (Eq.refl (op b b)))))
  have e11 : a = (op (op (op (op (op b b) (op b b)) (op b a)) b) (op b b)) := h a b (op b b)
  have e386 : (op (op (op (op b b) a) (op b a)) b) = (op (op (op (op b b) (op b b)) (op b a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b a)) b)) (Eq.refl (op b b))).trans ((e6.symm.trans e11).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) b)) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e397 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e217.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e457 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op b b)))).trans (e397.trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl (op (op b b) (op b b))))))
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e396 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e456 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op b b)))).trans (e396.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e458 : (op (op (op (op b b) (op b b)) (op b a)) b) = (op (op (op (op b b) (op b b)) (op b b)) b) := congrArg (fun t => op t b) (e457.symm.trans e456)
  have e459 : (op (op (op (op (op b b) b) (op b a)) b) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) b) (op b b)) := congrArg (fun t => op t (op b b)) ((e390.symm.trans e386).trans e458)
  have e47 : b = (op (op (op (op (op b b) (op b b)) (op b b)) b) (op b b)) := h b b (op b b)
  exact ((e7.trans e459).trans e47.symm)
