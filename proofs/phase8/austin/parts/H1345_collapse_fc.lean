import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((((y*z)*y)*w)*x)*y)*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:07:30.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 1296, "truncated": false, "nodes": 5418, "merges": 5417, "passes": 3, "seconds": 0.15}; 23 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z w : M, x = (op (op (op (op (op (op (op y z) y) w) x) y) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q q).symm⟩)
  have e684 : (op a b) = (op (op (op (op (op (op (op b a) b) a) (op a b)) b) b) b) := h (op a b) b a a
  have e1893 : a = (op (op (op (op (op (op b a) b) a) (op a b)) b) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e684.trans (congrArg (op (op (op (op (op (op (op b a) b) a) (op a b)) b) b)) (Eq.refl b))))
  have e36 : a = (op (op (op (op (op (op (op b a) b) a) a) b) b) b) := h a b a a
  have e3157 : (op (op (op (op (op (op b a) b) a) a) b) b) = (op (op (op (op (op b a) b) a) (op a b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op (op (op b a) b) a) a) b) b)) (Eq.refl b)).trans ((e36.symm.trans e1893).trans (congrArg (op (op (op (op (op (op b a) b) a) (op a b)) b)) (Eq.refl b))))
  have e695 : (op a b) = (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) b) b) := h (op a b) b b (op b b)
  have e1882 : a = (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) b) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e695.trans (congrArg (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) b)) (Eq.refl b))))
  have e3146 : (op (op (op (op (op (op b a) b) a) a) b) b) = (op (op (op (op (op b b) b) (op b b)) (op a b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op (op (op b a) b) a) a) b) b)) (Eq.refl b)).trans ((e36.symm.trans e1882).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b)) (Eq.refl b))))
  have e396 : b = (op (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) (op b b)) (op b b)) := h b (op b b) a a
  have e405 : b = (op (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op b b)) (op b b)) (op b b)) := h b (op b b) b (op a b)
  have e2166 : (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) (op b b)) = (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e396.symm.trans e405).trans (congrArg (op (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e3430 : (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) = (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b))) (Eq.refl (op b b))).trans (e2166.trans (congrArg (op (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b) (op b b))) (Eq.refl (op b b)))))
  have e5022 : (op (op (op (op (op b b) a) (op b b)) a) b) = (op (op (op (op (op b b) b) (op b b)) (op a b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) a) b)) (Eq.refl (op b b))).trans (e3430.trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op a b)) b)) (Eq.refl (op b b)))))
  have e407 : b = (op (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) (op b b)) (op b b)) := h b (op b b) b (op b b)
  have e2164 : (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) (op b b)) = (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) (op b b))) (Eq.refl (op b b))).trans ((e396.symm.trans e407).trans (congrArg (op (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) (op b b))) (Eq.refl (op b b)))))
  have e3428 : (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b)) = (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op (op b b) a) (op b b)) a) b) (op b b))) (Eq.refl (op b b))).trans (e2164.trans (congrArg (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) (op b b))) (Eq.refl (op b b)))))
  have e4680 : (op (op (op (op (op b b) a) (op b b)) a) b) = (op (op (op (op (op b b) b) (op b b)) (op b b)) b) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) a) b)) (Eq.refl (op b b))).trans (e3428.trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b)) (Eq.refl (op b b)))))
  have e252 : b = (op (op (op (op (op (op (op b a) b) a) b) b) b) b) := h b b a a
  have e1127 : (op b b) = (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) b) b) := h (op b b) b b (op b b)
  have e1460 : b = (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) b) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e1127.trans (congrArg (op (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b) b)) (Eq.refl b))))
  have e2724 : (op (op (op (op (op (op b a) b) a) b) b) b) = (op (op (op (op (op b b) b) (op b b)) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op (op (op b a) b) a) b) b) b)) (Eq.refl b)).trans ((e252.symm.trans e1460).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op b b)) b)) (Eq.refl b))))
  have e287 : b = (op (op (op (op (op (op (op b (op b b)) b) (op b b)) b) b) b) b) := h b b (op b b) (op b b)
  have e2280 : (op (op (op (op (op (op b a) b) a) b) b) b) = (op (op (op (op (op (op b (op b b)) b) (op b b)) b) b) b) := hinjR b _ _ ((congrArg (op (op (op (op (op (op (op b a) b) a) b) b) b)) (Eq.refl b)).trans ((e252.symm.trans e287).trans (congrArg (op (op (op (op (op (op (op b (op b b)) b) (op b b)) b) b) b)) (Eq.refl b))))
  have e5023 : (op (op (op (op (op (op b a) b) a) (op a b)) b) b) = (op (op (op (op (op (op (op b (op b b)) b) (op b b)) b) b) b) b) := congrArg (fun t => op t b) (((((e3157.symm.trans e3146).trans e5022.symm).trans e4680).trans e2724.symm).trans e2280)
  exact ((e1893.trans e5023).trans e287.symm)
