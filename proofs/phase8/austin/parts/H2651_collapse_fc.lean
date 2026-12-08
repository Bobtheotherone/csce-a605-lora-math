import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((y*(y*z))*((y*y)*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:16:22.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22678, "merges": 22636, "passes": 2, "seconds": 0.64}; 21 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op y (op y z)) (op (op y y) x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e23 : a = (op (op (op b (op b b)) (op (op b b) a)) b) := h a b b
  have e22 : a = (op (op (op b (op b a)) (op (op b b) a)) b) := h a b a
  have e20810 : (op (op b (op b a)) (op (op b b) a)) = (op (op b (op b b)) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op b (op b a)) (op (op b b) a))) (Eq.refl b)).trans ((e22.symm.trans e23).trans (congrArg (op (op (op b (op b b)) (op (op b b) a))) (Eq.refl b))))
  have e43 : a = (op (op (op b (op b (op (op b b) b))) (op (op b b) a)) b) := h a b (op (op b b) b)
  have e20790 : (op (op b (op b a)) (op (op b b) a)) = (op (op b (op b (op (op b b) b))) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op b (op b a)) (op (op b b) a))) (Eq.refl b)).trans ((e22.symm.trans e43).trans (congrArg (op (op (op b (op b (op (op b b) b))) (op (op b b) a))) (Eq.refl b))))
  have e9703 : (op (op b b) a) = (op (op (op b (op b b)) (op (op b b) (op (op b b) a))) b) := h (op (op b b) a) b b
  have e9702 : (op (op b b) a) = (op (op (op b (op b a)) (op (op b b) (op (op b b) a))) b) := h (op (op b b) a) b a
  have e11551 : (op (op b (op b a)) (op (op b b) (op (op b b) a))) = (op (op b (op b b)) (op (op b b) (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op b (op b a)) (op (op b b) (op (op b b) a)))) (Eq.refl b)).trans ((e9702.symm.trans e9703).trans (congrArg (op (op (op b (op b b)) (op (op b b) (op (op b b) a)))) (Eq.refl b))))
  have e9723 : (op (op b b) a) = (op (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) a))) b) := h (op (op b b) a) b (op (op b b) b)
  have e11531 : (op (op b (op b a)) (op (op b b) (op (op b b) a))) = (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op b (op b a)) (op (op b b) (op (op b b) a)))) (Eq.refl b)).trans ((e9702.symm.trans e9723).trans (congrArg (op (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) a)))) (Eq.refl b))))
  have e10274 : (op (op b b) b) = (op (op (op (op b b) (op (op b b) a)) (op (op (op b b) (op b b)) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) a
  have e10275 : (op (op b b) b) = (op (op (op (op b b) (op (op b b) b)) (op (op (op b b) (op b b)) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) b
  have e11004 : (op (op (op b b) (op (op b b) a)) (op (op (op b b) (op b b)) (op (op b b) b))) = (op (op (op b b) (op (op b b) b)) (op (op (op b b) (op b b)) (op (op b b) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op (op b b) a)) (op (op (op b b) (op b b)) (op (op b b) b)))) (Eq.refl (op b b))).trans ((e10274.symm.trans e10275).trans (congrArg (op (op (op (op b b) (op (op b b) b)) (op (op (op b b) (op b b)) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e21188 : (op (op b b) (op (op b b) a)) = (op (op b b) (op (op b b) b)) := hinjR (op (op (op b b) (op b b)) (op (op b b) b)) _ _ ((congrArg (op (op (op b b) (op (op b b) a))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) b)))).trans (e11004.trans (congrArg (op (op (op b b) (op (op b b) b))) (Eq.refl (op (op (op b b) (op b b)) (op (op b b) b))))))
  have e21189 : (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) b))) = (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) a))) := congrArg (op (op b (op b (op (op b b) b)))) e21188.symm
  have e10207 : (op (op b b) b) = (op (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) b))) b) := h (op (op b b) b) b (op (op b b) b)
  have e11068 : (op b b) = (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10207.trans (congrArg (op (op (op b (op b (op (op b b) b))) (op (op b b) (op (op b b) b)))) (Eq.refl b))))
  have e21190 : (op (op (op b (op b b)) (op (op b b) (op (op b b) a))) b) = (op (op b b) b) := congrArg (fun t => op t b) (((e11551.symm.trans e11531).trans e21189.symm).trans e11068.symm)
  have e21316 : (op (op b (op b (op (op b b) b))) (op (op b b) a)) = (op (op b (op b (op (op b b) b))) (op (op b b) b)) := congrArg (op (op b (op b (op (op b b) b)))) (e9703.trans e21190)
  have e21317 : (op (op (op b (op b b)) (op (op b b) a)) b) = (op (op (op b (op b (op (op b b) b))) (op (op b b) b)) b) := congrArg (fun t => op t b) ((e20810.symm.trans e20790).trans e21316)
  have e527 : b = (op (op (op b (op b (op (op b b) b))) (op (op b b) b)) b) := h b b (op (op b b) b)
  exact ((e23.trans e21317).trans e527.symm)
