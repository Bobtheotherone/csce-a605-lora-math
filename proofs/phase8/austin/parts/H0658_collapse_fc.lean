import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*y)*z)*(y*w))*(y*(x*x)))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:23.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 1296, "truncated": false, "nodes": 2890, "merges": 2879, "passes": 3, "seconds": 0.06}; 21 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z w : M, x = (op (op (op (op (op y y) z) (op y w)) (op y (op x x))) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q q).symm⟩)
  have e181 : a = (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) b)) (op (op b b) (op a a))) (op b b)) := h a (op b b) a b
  have e180 : a = (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) a)) (op (op b b) (op a a))) (op b b)) := h a (op b b) a a
  have e2384 : (op (op (op (op (op b b) (op b b)) a) (op (op b b) a)) (op (op b b) (op a a))) = (op (op (op (op (op b b) (op b b)) a) (op (op b b) b)) (op (op b b) (op a a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) a)) (op (op b b) (op a a)))) (Eq.refl (op b b))).trans ((e180.symm.trans e181).trans (congrArg (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) b)) (op (op b b) (op a a)))) (Eq.refl (op b b)))))
  have e215 : a = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op a a))) (op b b)) := h a (op b b) (op b b) (op b b)
  have e2350 : (op (op (op (op (op b b) (op b b)) a) (op (op b b) a)) (op (op b b) (op a a))) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op a a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) a)) (op (op b b) (op a a)))) (Eq.refl (op b b))).trans ((e180.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op a a)))) (Eq.refl (op b b)))))
  have e1116 : (op b b) = (op (op (op (op (op b b) a) (op b a)) (op b (op (op b b) (op b b)))) b) := h (op b b) b a a
  have e1471 : b = (op (op (op (op b b) a) (op b a)) (op b (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e1116.trans (congrArg (op (op (op (op (op b b) a) (op b a)) (op b (op (op b b) (op b b))))) (Eq.refl b))))
  have e1121 : (op b b) = (op (op (op (op (op b b) a) (op b (op b b))) (op b (op (op b b) (op b b)))) b) := h (op b b) b a (op b b)
  have e1466 : b = (op (op (op (op b b) a) (op b (op b b))) (op b (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e1121.trans (congrArg (op (op (op (op (op b b) a) (op b (op b b))) (op b (op (op b b) (op b b))))) (Eq.refl b))))
  have e2730 : (op (op (op b b) a) (op b a)) = (op (op (op b b) a) (op b (op b b))) := hinjR (op b (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) a) (op b a))) (Eq.refl (op b (op (op b b) (op b b))))).trans ((e1471.symm.trans e1466).trans (congrArg (op (op (op (op b b) a) (op b (op b b)))) (Eq.refl (op b (op (op b b) (op b b)))))))
  have e1133 : (op b b) = (op (op (op (op (op b b) (op a a)) (op b (op b b))) (op b (op (op b b) (op b b)))) b) := h (op b b) b (op a a) (op b b)
  have e1454 : b = (op (op (op (op b b) (op a a)) (op b (op b b))) (op b (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e1133.trans (congrArg (op (op (op (op (op b b) (op a a)) (op b (op b b))) (op b (op (op b b) (op b b))))) (Eq.refl b))))
  have e2718 : (op (op (op b b) a) (op b a)) = (op (op (op b b) (op a a)) (op b (op b b))) := hinjR (op b (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) a) (op b a))) (Eq.refl (op b (op (op b b) (op b b))))).trans ((e1471.symm.trans e1454).trans (congrArg (op (op (op (op b b) (op a a)) (op b (op b b)))) (Eq.refl (op b (op (op b b) (op b b)))))))
  have e2791 : (op (op b b) a) = (op (op b b) (op a a)) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b (op b b)))).trans ((e2730.symm.trans e2718).trans (congrArg (op (op (op b b) (op a a))) (Eq.refl (op b (op b b))))))
  have e1151 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b (op b b))) (op b (op (op b b) (op b b)))) b) := h (op b b) b (op b b) (op b b)
  have e1436 : b = (op (op (op (op b b) (op b b)) (op b (op b b))) (op b (op (op b b) (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e1151.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b (op b b))) (op b (op (op b b) (op b b))))) (Eq.refl b))))
  have e2700 : (op (op (op b b) a) (op b a)) = (op (op (op b b) (op b b)) (op b (op b b))) := hinjR (op b (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) a) (op b a))) (Eq.refl (op b (op (op b b) (op b b))))).trans ((e1471.symm.trans e1436).trans (congrArg (op (op (op (op b b) (op b b)) (op b (op b b)))) (Eq.refl (op b (op (op b b) (op b b)))))))
  have e2788 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op b (op b b)) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b (op b b)))).trans ((e2730.symm.trans e2700).trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b (op b b))))))
  have e2792 : (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op a a))) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) := congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b)))) (e2791.symm.trans e2788)
  have e2793 : (op (op (op (op (op (op b b) (op b b)) a) (op (op b b) b)) (op (op b b) (op a a))) (op b b)) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((e2384.symm.trans e2350).trans e2792)
  have e431 : b = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op (op b b) (op b b))) (op b b)) := h b (op b b) (op b b) (op b b)
  exact ((e181.trans e2793).trans e431.symm)
