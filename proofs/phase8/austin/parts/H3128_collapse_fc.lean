import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*z)*(y*y))*y)*((y*y)*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:17:41.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 560, "merges": 559, "passes": 4, "seconds": 0.01}; 23 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y z) (op y y)) y) (op (op y y) x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e119 : (op a b) = (op (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op a b))) b) := h (op a b) b (op b b)
  have e298 : a = (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op a b))) := hinjR b _ _ ((congrArg (op a) (Eq.refl b)).trans (e119.trans (congrArg (op (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op a b)))) (Eq.refl b))))
  have e186 : (op b b) = (op (op (op (op (op b a) (op b b)) b) (op (op b b) (op b b))) b) := h (op b b) b a
  have e241 : b = (op (op (op (op b a) (op b b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op (op b a) (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op b b))) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e420 : (op (op (op b a) (op b b)) b) = (op (op (op b (op b b)) (op b b)) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op b a) (op b b)) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op (op b (op b b)) (op b b)) b)) (Eq.refl (op (op b b) (op b b))))))
  have e187 : (op b b) = (op (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b))) b) := h (op b b) b b
  have e240 : b = (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e187.trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op (op b b) (op b b)))) (Eq.refl b))))
  have e424 : (op (op (op b a) (op b b)) b) = (op (op (op b b) (op b b)) b) := hinjR (op (op b b) (op b b)) _ _ ((congrArg (op (op (op (op b a) (op b b)) b)) (Eq.refl (op (op b b) (op b b)))).trans ((e241.symm.trans e240).trans (congrArg (op (op (op (op b b) (op b b)) b)) (Eq.refl (op (op b b) (op b b))))))
  have e454 : (op (op b a) (op b b)) = (op (op b b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op b a) (op b b))) (Eq.refl b)).trans (e424.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl b))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e213 : (op b b) = (op (op (op (op (op (op b b) (op a b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) (op a b)
  have e218 : (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op (op b b) (op a b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e213).trans (congrArg (op (op (op (op (op (op b b) (op a b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e402 : (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) = (op (op (op (op b b) (op a b)) (op (op b b) (op b b))) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e218.trans (congrArg (op (op (op (op (op b b) (op a b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e432 : (op (op (op b b) a) (op (op b b) (op b b))) = (op (op (op b b) (op a b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e402.trans (congrArg (op (op (op (op b b) (op a b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e521 : (op (op b b) a) = (op (op b b) (op a b)) := hinjR (op (op b a) (op b b)) _ _ ((congrArg (op (op (op b b) a)) e454).trans (e432.trans (congrArg (op (op (op b b) (op a b))) e454.symm)))
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) = (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op (op b b) (op b b)) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b)) = (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b)) := hinjR (op (op (op b b) (op b b)) (op b b)) _ _ ((congrArg (op (op (op (op (op b b) a) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b)))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op b b))))))
  have e430 : (op (op (op b b) a) (op (op b b) (op b b))) = (op (op (op b b) (op b b)) (op (op b b) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e400.trans (congrArg (op (op (op (op b b) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e460 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op (op b a) (op b b)) _ _ ((congrArg (op (op (op b b) a)) e454).trans (e430.trans (congrArg (op (op (op b b) (op b b))) e454.symm)))
  have e522 : (op (op (op (op b (op b b)) (op b b)) b) (op (op b b) (op a b))) = (op (op (op (op b a) (op b b)) b) (op (op b b) (op b b))) := congr (congrArg op e420.symm) (e521.symm.trans e460)
  exact ((e298.trans e522).trans e241.symm)
