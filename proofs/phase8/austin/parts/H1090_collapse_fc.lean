import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*((y*y)*z))*(y*x))*y)*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:32.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 2, "universe": 22, "instances": 10648, "truncated": false, "nodes": 33350, "merges": 33292, "passes": 3, "seconds": 1.0}; 32 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y (op (op y y) z)) (op y x)) y) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e4466 : (op a (op b b)) = (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b)))) (op b b)) (op b b)) := h (op a (op b b)) (op b b) a
  have e16561 : a = (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b)))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op a) (Eq.refl (op b b))).trans (e4466.trans (congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b)))) (op b b))) (Eq.refl (op b b)))))
  have e110 : a = (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b)) (op b b)) := h a (op b b) a
  have e26745 : (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b)) = (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b)))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b))) (Eq.refl (op b b))).trans ((e110.symm.trans e16561).trans (congrArg (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b))))) (Eq.refl (op b b)))))
  have e111 : a = (op (op (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a)) (op b b)) (op b b)) := h a (op b b) b
  have e20726 : (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b)) = (op (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b))) (Eq.refl (op b b))).trans ((e110.symm.trans e111).trans (congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a)) (op b b))) (Eq.refl (op b b)))))
  have e30910 : (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) = (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a))) (Eq.refl (op b b))).trans (e20726.trans (congrArg (op (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a))) (Eq.refl (op b b)))))
  have e131 : a = (op (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a)) (op b b)) (op b b)) := h a (op b b) (op (op b b) b)
  have e20706 : (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b)) = (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) (op b b))) (Eq.refl (op b b))).trans ((e110.symm.trans e131).trans (congrArg (op (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a)) (op b b))) (Eq.refl (op b b)))))
  have e30890 : (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a)) = (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) a))) (Eq.refl (op b b))).trans (e20706.trans (congrArg (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a))) (Eq.refl (op b b)))))
  have e9703 : (op (op b b) a) = (op (op (op (op b (op (op b b) b)) (op b (op (op b b) a))) b) b) := h (op (op b b) a) b b
  have e9702 : (op (op b b) a) = (op (op (op (op b (op (op b b) a)) (op b (op (op b b) a))) b) b) := h (op (op b b) a) b a
  have e11551 : (op (op (op b (op (op b b) a)) (op b (op (op b b) a))) b) = (op (op (op b (op (op b b) b)) (op b (op (op b b) a))) b) := hinjR b _ _ ((congrArg (op (op (op (op b (op (op b b) a)) (op b (op (op b b) a))) b)) (Eq.refl b)).trans ((e9702.symm.trans e9703).trans (congrArg (op (op (op (op b (op (op b b) b)) (op b (op (op b b) a))) b)) (Eq.refl b))))
  have e21735 : (op (op b (op (op b b) a)) (op b (op (op b b) a))) = (op (op b (op (op b b) b)) (op b (op (op b b) a))) := hinjR b _ _ ((congrArg (op (op (op b (op (op b b) a)) (op b (op (op b b) a)))) (Eq.refl b)).trans (e11551.trans (congrArg (op (op (op b (op (op b b) b)) (op b (op (op b b) a)))) (Eq.refl b))))
  have e10186 : (op (op b b) b) = (op (op (op (op b (op (op b b) a)) (op b (op (op b b) b))) b) b) := h (op (op b b) b) b a
  have e11089 : (op b b) = (op (op (op b (op (op b b) a)) (op b (op (op b b) b))) b) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10186.trans (congrArg (op (op (op (op b (op (op b b) a)) (op b (op (op b b) b))) b)) (Eq.refl b))))
  have e21273 : b = (op (op b (op (op b b) a)) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e11089.trans (congrArg (op (op (op b (op (op b b) a)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e10207 : (op (op b b) b) = (op (op (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b))) b) b) := h (op (op b b) b) b (op (op b b) b)
  have e11068 : (op b b) = (op (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b))) b) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10207.trans (congrArg (op (op (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b))) b)) (Eq.refl b))))
  have e21252 : b = (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e11068.trans (congrArg (op (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b)))) (Eq.refl b))))
  have e31436 : (op b (op (op b b) a)) = (op b (op (op b b) (op (op b b) b))) := hinjR (op b (op (op b b) b)) _ _ ((congrArg (op (op b (op (op b b) a))) (Eq.refl (op b (op (op b b) b)))).trans ((e21273.symm.trans e21252).trans (congrArg (op (op b (op (op b b) (op (op b b) b)))) (Eq.refl (op b (op (op b b) b))))))
  have e10187 : (op (op b b) b) = (op (op (op (op b (op (op b b) b)) (op b (op (op b b) b))) b) b) := h (op (op b b) b) b b
  have e11088 : (op b b) = (op (op (op b (op (op b b) b)) (op b (op (op b b) b))) b) := hinjR b _ _ ((congrArg (op (op b b)) (Eq.refl b)).trans (e10187.trans (congrArg (op (op (op (op b (op (op b b) b)) (op b (op (op b b) b))) b)) (Eq.refl b))))
  have e21272 : b = (op (op b (op (op b b) b)) (op b (op (op b b) b))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e11088.trans (congrArg (op (op (op b (op (op b b) b)) (op b (op (op b b) b)))) (Eq.refl b))))
  have e31456 : (op b (op (op b b) a)) = (op b (op (op b b) b)) := hinjR (op b (op (op b b) b)) _ _ ((congrArg (op (op b (op (op b b) a))) (Eq.refl (op b (op (op b b) b)))).trans ((e21273.symm.trans e21272).trans (congrArg (op (op b (op (op b b) b))) (Eq.refl (op b (op (op b b) b))))))
  have e31457 : (op (op b (op (op b b) (op (op b b) b))) (op b (op (op b b) b))) = (op (op b (op (op b b) a)) (op b (op (op b b) a))) := congr (congrArg op e31436.symm) e31456.symm
  have e31458 : (op (op (op b (op (op b b) b)) (op b (op (op b b) a))) b) = (op b b) := congrArg (fun t => op t b) ((e21735.symm.trans e31457.symm).trans e21252.symm)
  have e31459 : (op (op (op (op b (op (op b b) b)) (op b (op (op b b) a))) b) b) = (op (op b b) b) := congrArg (fun t => op t b) e31458
  have e31618 : (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) a)) = (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) b)) := congrArg (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b)))) (e9703.trans e31459)
  have e31619 : (op (op (op (op b b) (op (op (op b b) (op b b)) b)) (op (op b b) a)) (op b b)) = (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) b)) (op b b)) := congrArg (fun t => op t (op b b)) ((e30910.symm.trans e30890).trans e31618)
  have e31620 : (op (op (op (op b b) (op (op (op b b) (op b b)) a)) (op (op b b) (op a (op b b)))) (op b b)) = (op (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) b)) (op b b)) (op b b)) := congrArg (fun t => op t (op b b)) ((e26745.symm.trans e20726).trans e31619)
  have e615 : b = (op (op (op (op (op b b) (op (op (op b b) (op b b)) (op (op b b) b))) (op (op b b) b)) (op b b)) (op b b)) := h b (op b b) (op (op b b) b)
  exact ((e16561.trans e31620).trans e615.symm)
