import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*(y*z))*y)*((y*y)*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:05:16.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 23166, "merges": 23120, "passes": 3, "seconds": 0.48}; 23 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y (op y z)) y) (op (op y y) x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e23 : a = (op (op (op (op b (op b b)) b) (op (op b b) a)) b) := h a b b
  have e22 : a = (op (op (op (op b (op b a)) b) (op (op b b) a)) b) := h a b a
  have e20810 : (op (op (op b (op b a)) b) (op (op b b) a)) = (op (op (op b (op b b)) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b (op b a)) b) (op (op b b) a))) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) a))) (Eq.refl b))))
  have e43 : a = (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) a)) b) := h a b (op (op b b) b)
  have e20790 : (op (op (op b (op b a)) b) (op (op b b) a)) = (op (op (op b (op b (op (op b b) b))) b) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op b (op b a)) b) (op (op b b) a))) (Eq.refl b)).trans ((e22.symm.trans e43).trans (congrArg (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) a))) (Eq.refl b))))
  have e9703 : (op (op b b) a) = (op (op (op (op b (op b b)) b) (op (op b b) (op (op b b) a))) b) := h (op (op b b) a) b b
  have e9702 : (op (op b b) a) = (op (op (op (op b (op b a)) b) (op (op b b) (op (op b b) a))) b) := h (op (op b b) a) b a
  have e11551 : (op (op (op b (op b a)) b) (op (op b b) (op (op b b) a))) = (op (op (op b (op b b)) b) (op (op b b) (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op (op b (op b a)) b) (op (op b b) (op (op b b) a)))) (Eq.refl b)).trans ((e9702.symm.trans e9703).trans (congrArg (op (op (op (op b (op b b)) b) (op (op b b) (op (op b b) a)))) (Eq.refl b))))
  have e10186 : (op (op b b) b) = (op (op (op (op b (op b a)) b) (op (op b b) (op (op b b) b))) b) := h (op (op b b) b) b a
  have e11089 : (op b b) = (op (op (op b (op b a)) b) (op (op b b) (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10186.trans (congrArg (op (op (op (op b (op b a)) b) (op (op b b) (op (op b b) b)))) (Eq.refl b))))
  have e10207 : (op (op b b) b) = (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) (op (op b b) b))) b) := h (op (op b b) b) b (op (op b b) b)
  have e11068 : (op b b) = (op (op (op b (op b (op (op b b) b))) b) (op (op b b) (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10207.trans (congrArg (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) (op (op b b) b)))) (Eq.refl b))))
  have e21252 : (op (op b (op b a)) b) = (op (op b (op b (op (op b b) b))) b) := hinjR (op (op b b) (op (op b b) b)) _ _ ((congrArg (op (op (op b (op b a)) b)) (Eq.refl (op (op b b) (op (op b b) b)))).trans ((e11089.symm.trans e11068).trans (congrArg (op (op (op b (op b (op (op b b) b))) b)) (Eq.refl (op (op b b) (op (op b b) b))))))
  have e10274 : (op (op b b) b) = (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) a
  have e10275 : (op (op b b) b) = (op (op (op (op (op b b) (op (op b b) b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) b
  have e11004 : (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b))) = (op (op (op (op b b) (op (op b b) b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op b b) a)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b)))) (Eq.refl (op b b))).trans ((e10274.symm.trans e10275).trans (congrArg (op (op (op (op (op b b) (op (op b b) b)) (op b b)) (op (op (op b b) (op b b)) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e21188 : (op (op (op b b) (op (op b b) a)) (op b b)) = (op (op (op b b) (op (op b b) b)) (op b b)) := hinjR (op (op (op b b) (op b b)) (op (op b b) b)) _ _ ((congrArg (op (op (op (op b b) (op (op b b) a)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) b)))).trans (e11004.trans (congrArg (op (op (op (op b b) (op (op b b) b)) (op b b))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) b))))))
  have e21650 : (op (op b b) (op (op b b) a)) = (op (op b b) (op (op b b) b)) := hinjR (op b b) _ _ ((congrArg (op (op (op b b) (op (op b b) a))) (Eq.refl (op b b))).trans (e21188.trans (congrArg (op (op (op b b) (op (op b b) b))) (Eq.refl (op b b)))))
  have e21651 : (op (op (op b (op b (op (op b b) b))) b) (op (op b b) (op (op b b) b))) = (op (op (op b (op b a)) b) (op (op b b) (op (op b b) a))) := congr (congrArg op e21252.symm) e21650.symm
  have e21652 : (op (op (op (op b (op b b)) b) (op (op b b) (op (op b b) a))) b) = (op (op b b) b) := congrArg (fun t => op t b) ((e11551.symm.trans e21651.symm).trans e11068.symm)
  have e21781 : (op (op (op b (op b (op (op b b) b))) b) (op (op b b) a)) = (op (op (op b (op b (op (op b b) b))) b) (op (op b b) b)) := congrArg (op (op (op b (op b (op (op b b) b))) b)) (e9703.trans e21652)
  have e21782 : (op (op (op (op b (op b b)) b) (op (op b b) a)) b) = (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) b)) b) := congrArg (fun t => op t b) ((e20810.symm.trans e20790).trans e21781)
  have e527 : b = (op (op (op (op b (op b (op (op b b) b))) b) (op (op b b) b)) b) := h b b (op (op b b) b)
  exact ((e23.trans e21782).trans e527.symm)
