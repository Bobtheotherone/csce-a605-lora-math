import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*z)*(y*(y*x)))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:04:58.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 526, "merges": 525, "passes": 2, "seconds": 0.01}; 42 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) z) (op y (op y x))) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op (op (op (op b b) (op b b)) b) (op (op b b) (op (op b b) a))) (op b b)) := h a (op b b) b
  have e30 : a = (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) a))) (op b b)) := h a (op b b) a
  have e374 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) a))) = (op (op (op (op b b) (op b b)) b) (op (op b b) (op (op b b) a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) a)))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op (op b b) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) a))) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) a))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) a)))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) a)))) (Eq.refl (op b b)))))
  have e186 : (op b b) = (op (op (op (op b b) a) (op b (op b (op b b)))) b) := h (op b b) b a
  have e241 : b = (op (op (op b b) a) (op b (op b (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op b b) a) (op b (op b (op b b))))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op (op b b) (op b b)) (op b (op b (op b b)))) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) (op b b)) (op b (op b (op b b)))) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op b b) (op b b)) (op b (op b (op b b))))) (Eq.refl b))))
  have e420 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op b (op b (op b b))) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b (op b (op b b))))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b (op b (op b b)))))))
  have e421 : (op (op b b) (op (op b b) a)) = (op (op b b) (op (op b b) (op b b))) := congrArg (op (op b b)) e420
  have e422 : (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) := congrArg (op (op (op (op b b) (op b b)) (op b b))) e421
  have e423 : (op (op (op (op (op b b) (op b b)) b) (op (op b b) (op (op b b) a))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := congrArg (fun t => op t (op b b)) ((e374.symm.trans e370).trans e422)
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) (op b b)
  have e42 : b = (op (op (op (op b b) a) (op b (op b b))) b) := h b b a
  have e43 : b = (op (op (op (op b b) b) (op b (op b b))) b) := h b b b
  have e364 : (op (op (op b b) a) (op b (op b b))) = (op (op (op b b) b) (op b (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op b (op b b)))) (Eq.refl b)).trans ((e42.symm.trans e43).trans (congrArg (op (op (op (op b b) b) (op b (op b b)))) (Eq.refl b))))
  have e47 : b = (op (op (op (op b b) (op b b)) (op b (op b b))) b) := h b b (op b b)
  have e360 : (op (op (op b b) a) (op b (op b b))) = (op (op (op b b) (op b b)) (op b (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op b (op b b)))) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op b b) (op b b)) (op b (op b b)))) (Eq.refl b))))
  have e433 : (op b (op b b)) = (op b a) := congrArg (op b) ((e215.trans e423.symm).trans e31.symm)
  have e436 : (op (op (op b b) (op b b)) (op b (op b b))) = (op (op (op b b) (op b b)) (op b a)) := congrArg (op (op (op b b) (op b b))) e433
  have e210 : (op b b) = (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op (op b b) (op b b)))) (op b b)) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) (op b b)))) = (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op (op b b) (op b b)))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e401 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b a)) := hinjR (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e217.trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e216 : (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) (op b b)))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b)))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op (op b b) (op b b))))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op b b) (op (op b b) (op b b))) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op b b) (op (op b b) (op b b))))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op b b) (op (op b b) (op b b)))))))
  have e437 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op ((e215.trans e423.symm).trans e31.symm)) ((e215.trans e423.symm).trans e31.symm)
  have e441 : (op (op (op b b) (op b b)) (op b b)) = (op (op a a) a) := congr (congrArg op e437) ((e215.trans e423.symm).trans e31.symm)
  have e161 : (op b a) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) (op b a)))) (op a a)) := h (op b a) (op a a) (op b b)
  have e12 : a = (op (op (op (op (op a a) (op a a)) a) (op (op a a) (op (op a a) a))) (op a a)) := h a (op a a) a
  have e13 : a = (op (op (op (op (op a a) (op a a)) b) (op (op a a) (op (op a a) a))) (op a a)) := h a (op a a) b
  have e389 : (op (op (op (op a a) (op a a)) a) (op (op a a) (op (op a a) a))) = (op (op (op (op a a) (op a a)) b) (op (op a a) (op (op a a) a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op a a) (op (op a a) a)))) (Eq.refl (op a a))).trans ((e12.symm.trans e13).trans (congrArg (op (op (op (op (op a a) (op a a)) b) (op (op a a) (op (op a a) a)))) (Eq.refl (op a a)))))
  have e17 : a = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) a))) (op a a)) := h a (op a a) (op b b)
  have e385 : (op (op (op (op a a) (op a a)) a) (op (op a a) (op (op a a) a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op a a) (op (op a a) a)))) (Eq.refl (op a a))).trans ((e12.symm.trans e17).trans (congrArg (op (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) a)))) (Eq.refl (op a a)))))
  have e438 : (op (op (op b b) a) (op b (op b b))) = (op (op a a) (op b a)) := congr (congrArg op (e420.trans e437)) e433
  have e442 : (op (op a a) (op (op a a) a)) = (op (op a a) (op (op a a) (op b a))) := congrArg (op (op a a)) (((((e441.symm.trans e400.symm).trans e401).trans e436.symm).trans e360.symm).trans e438)
  have e443 : (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) (op b a)))) := congrArg (op (op (op (op a a) (op a a)) (op b b))) e442
  have e444 : (op (op (op (op (op a a) (op a a)) b) (op (op a a) (op (op a a) a))) (op a a)) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op a a) (op (op a a) (op b a)))) (op a a)) := congrArg (fun t => op t (op a a)) ((e389.symm.trans e385).trans e443)
  have e445 : (op b (op b (op b b))) = (op b a) := congrArg (op b) (((e433.trans e161).trans e444.symm).trans e13.symm)
  have e446 : (op (op (op b b) (op b b)) (op b (op b (op b b)))) = (op (op a a) a) := congr (congrArg op e437) (((e445.trans e161).trans e444.symm).trans e13.symm)
  have e448 : (op (op (op (op b b) b) (op b (op b b))) b) = (op b b) := congrArg (fun t => op t b) (((((((e364.symm.trans e360).trans e436).trans e401.symm).trans e400).trans e441).trans e446.symm).trans e236.symm)
  exact ((((e31.trans e423).trans e215.symm).trans e448.symm).trans e43.symm)
