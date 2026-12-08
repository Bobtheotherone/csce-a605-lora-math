import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*((y*z)*y))*(y*x))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:18:33.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 22722, "merges": 22678, "passes": 2, "seconds": 0.78}; 30 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) (op (op y z) y)) (op y x)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e43 : a = (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b a)) b) := h a b (op (op b b) b)
  have e506 : b = (op (op (op (op b b) (op (op b a) b)) (op b b)) b) := h b b a
  have e507 : b = (op (op (op (op b b) (op (op b b) b)) (op b b)) b) := h b b b
  have e20348 : (op (op (op b b) (op (op b a) b)) (op b b)) = (op (op (op b b) (op (op b b) b)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) (op (op b a) b)) (op b b))) (Eq.refl b)).trans ((e506.symm.trans e507).trans (congrArg (op (op (op (op b b) (op (op b b) b)) (op b b))) (Eq.refl b))))
  have e527 : b = (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b b)) b) := h b b (op (op b b) b)
  have e20328 : (op (op (op b b) (op (op b a) b)) (op b b)) = (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) (op (op b a) b)) (op b b))) (Eq.refl b)).trans ((e506.symm.trans e527).trans (congrArg (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b b))) (Eq.refl b))))
  have e10207 : (op (op b b) b) = (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b b) b))) b) := h (op (op b b) b) b (op (op b b) b)
  have e11068 : (op b b) = (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10207.trans (congrArg (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10275 : (op (op b b) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op b b))) (op (op b b) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) b
  have e10274 : (op (op b b) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) a
  have e11004 : (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b b) b))) = (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op b b))) (op (op b b) (op (op b b) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b))).trans ((e10274.symm.trans e10275).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op b b))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e10295 : (op (op b b) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b b) b))) (op b b)) := h (op (op b b) b) (op b b) (op (op b b) b)
  have e10984 : (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b b) b))) = (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b b) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b))).trans ((e10274.symm.trans e10295).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b b) b)))) (Eq.refl (op b b)))))
  have e21170 : (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) = (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) := hinjR (op (op b b) (op (op b b) b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b)))) (Eq.refl (op (op b b) (op (op b b) b)))).trans (e10984.trans (congrArg (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b)))) (Eq.refl (op (op b b) (op (op b b) b))))))
  have e10186 : (op (op b b) b) = (op (op (op (op b b) (op (op b a) b)) (op b (op (op b b) b))) b) := h (op (op b b) b) b a
  have e11089 : (op b b) = (op (op (op b b) (op (op b a) b)) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10186.trans (congrArg (op (op (op (op b b) (op (op b a) b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10187 : (op (op b b) b) = (op (op (op (op b b) (op (op b b) b)) (op b (op (op b b) b))) b) := h (op (op b b) b) b b
  have e11088 : (op b b) = (op (op (op b b) (op (op b b) b)) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10187.trans (congrArg (op (op (op (op b b) (op (op b b) b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e21272 : (op (op b b) (op (op b a) b)) = (op (op b b) (op (op b b) b)) := hinjR (op b (op (op b b) b)) _ _ ((congrArg (op (op (op b b) (op (op b a) b))) (Eq.refl (op b (op (op b b) b)))).trans ((e11089.symm.trans e11088).trans (congrArg (op (op (op b b) (op (op b b) b))) (Eq.refl (op b (op (op b b) b))))))
  have e21273 : (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b b) b))) = (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b a) b))) := congr (congrArg op e21170.symm) e21272.symm
  have e9306 : (op (op b a) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b a) b))) (op b b)) := h (op (op b a) b) (op b b) a
  have e9327 : (op (op b a) b) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b a) b))) (op b b)) := h (op (op b a) b) (op b b) (op (op b b) b)
  have e11910 : (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b a) b))) = (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b a) b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) a) (op b b))) (op (op b b) (op (op b a) b)))) (Eq.refl (op b b))).trans ((e9306.symm.trans e9327).trans (congrArg (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b a) b)))) (Eq.refl (op b b)))))
  have e21274 : (op (op (op (op (op b b) (op b b)) (op (op (op b b) b) (op b b))) (op (op b b) (op (op b b) b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op (op (op b b) (op (op b b) b)) (op b b))) (op (op b b) (op (op b a) b))) (op b b)) := congrArg (fun t => op t (op b b)) (((e11004.symm.trans e10984).trans e21273).trans e11910)
  have e21396 : (op b (op (op b b) b)) = (op b (op (op b a) b)) := congrArg (op b) ((e10275.trans e21274).trans e9327.symm)
  have e21397 : (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b b) b))) = (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b a) b))) := congrArg (op (op (op b b) (op (op b (op (op b b) b)) b))) e21396
  have e9239 : (op (op b a) b) = (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b a) b))) b) := h (op (op b a) b) b (op (op b b) b)
  have e11994 : (op b a) = (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b a) b))) := hinjR b _ _ ((congrArg (op (op b a)) (Eq.refl b)).trans (e9239.trans (congrArg (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b (op (op b a) b)))) (Eq.refl b))))
  have e21757 : (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b b)) = (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b a)) := congrArg (op (op (op b b) (op (op b (op (op b b) b)) b))) ((e11068.trans e21397).trans e11994.symm)
  have e21758 : (op (op (op (op b b) (op (op b b) b)) (op b b)) b) = (op (op (op (op b b) (op (op b (op (op b b) b)) b)) (op b a)) b) := congrArg (fun t => op t b) ((e20348.symm.trans e20328).trans e21757)
  exact ((e43.trans e21758.symm).trans e507.symm)
