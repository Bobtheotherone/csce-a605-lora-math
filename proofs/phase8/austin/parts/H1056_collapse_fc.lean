import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = (((y*y)*z)*((y*(y*x))*y))*y`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:06:29.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 562, "merges": 561, "passes": 2, "seconds": 0.01}; 46 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op y y) z) (op (op y (op y x)) y)) y)) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s p0 = op t p0 → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s p0)).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e31 : a = (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) (op (op b b) a)) (op b b))) (op b b)) := h a (op b b) b
  have e30 : a = (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) a)) (op b b))) (op b b)) := h a (op b b) a
  have e374 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) a)) (op b b))) = (op (op (op (op b b) (op b b)) b) (op (op (op b b) (op (op b b) a)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) a)) (op b b)))) (Eq.refl (op b b))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) (op (op b b) a)) (op b b)))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) a)) (op b b))) (op b b)) := h a (op b b) (op b b)
  have e370 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) a)) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) a)) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) a)) (op b b)))) (Eq.refl (op b b))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) a)) (op b b)))) (Eq.refl (op b b)))))
  have e186 : (op b b) = (op (op (op (op b b) a) (op (op b (op b (op b b))) b)) b) := h (op b b) b a
  have e241 : b = (op (op (op b b) a) (op (op b (op b (op b b))) b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e186.trans (congrArg (op (op (op (op b b) a) (op (op b (op b (op b b))) b))) (Eq.refl b))))
  have e191 : (op b b) = (op (op (op (op b b) (op b b)) (op (op b (op b (op b b))) b)) b) := h (op b b) b (op b b)
  have e236 : b = (op (op (op b b) (op b b)) (op (op b (op b (op b b))) b)) := hinjR b _ _ ((congrArg (op b) (Eq.refl b)).trans (e191.trans (congrArg (op (op (op (op b b) (op b b)) (op (op b (op b (op b b))) b))) (Eq.refl b))))
  have e420 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR (op (op b (op b (op b b))) b) _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op (op b (op b (op b b))) b))).trans ((e241.symm.trans e236).trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op (op b (op b (op b b))) b)))))
  have e421 : (op (op b b) (op (op b b) a)) = (op (op b b) (op (op b b) (op b b))) := congrArg (op (op b b)) e420
  have e422 : (op (op (op b b) (op (op b b) a)) (op b b)) = (op (op (op b b) (op (op b b) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) e421
  have e423 : (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) a)) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) := congrArg (op (op (op (op b b) (op b b)) (op b b))) e422
  have e424 : (op (op (op (op (op b b) (op b b)) b) (op (op (op b b) (op (op b b) a)) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((e374.symm.trans e370).trans e423)
  have e215 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) (op b b)
  have e42 : b = (op (op (op (op b b) a) (op (op b (op b b)) b)) b) := h b b a
  have e43 : b = (op (op (op (op b b) b) (op (op b (op b b)) b)) b) := h b b b
  have e364 : (op (op (op b b) a) (op (op b (op b b)) b)) = (op (op (op b b) b) (op (op b (op b b)) b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op b (op b b)) b))) (Eq.refl b)).trans ((e42.symm.trans e43).trans (congrArg (op (op (op (op b b) b) (op (op b (op b b)) b))) (Eq.refl b))))
  have e47 : b = (op (op (op (op b b) (op b b)) (op (op b (op b b)) b)) b) := h b b (op b b)
  have e360 : (op (op (op b b) a) (op (op b (op b b)) b)) = (op (op (op b b) (op b b)) (op (op b (op b b)) b)) := hinjR b _ _ ((congrArg (op (op (op (op b b) a) (op (op b (op b b)) b))) (Eq.refl b)).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op b b) (op b b)) (op (op b (op b b)) b))) (Eq.refl b))))
  have e442 : (op (op b b) (op b b)) = (op a a) := congr (congrArg op ((e215.trans e424.symm).trans e31.symm)) ((e215.trans e424.symm).trans e31.symm)
  have e437 : (op b (op b b)) = (op b a) := congrArg (op b) ((e215.trans e424.symm).trans e31.symm)
  have e157 : (op b a) = (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op (op a a) (op b a))) (op a a))) (op a a)) := h (op b a) (op a a) b
  have e156 : (op b a) = (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op (op a a) (op b a))) (op a a))) (op a a)) := h (op b a) (op a a) a
  have e266 : (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op (op a a) (op b a))) (op a a))) = (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op (op a a) (op b a))) (op a a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op (op a a) (op b a))) (op a a)))) (Eq.refl (op a a))).trans ((e156.symm.trans e157).trans (congrArg (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op (op a a) (op b a))) (op a a)))) (Eq.refl (op a a)))))
  have e161 : (op b a) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) (op b a))) (op a a))) (op a a)) := h (op b a) (op a a) (op b b)
  have e262 : (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op (op a a) (op b a))) (op a a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) (op b a))) (op a a))) := hinjR (op a a) _ _ ((congrArg (op (op (op (op (op a a) (op a a)) a) (op (op (op a a) (op (op a a) (op b a))) (op a a)))) (Eq.refl (op a a))).trans ((e156.symm.trans e161).trans (congrArg (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) (op b a))) (op a a)))) (Eq.refl (op a a)))))
  have e447 : (op (op (op b b) (op b b)) (op b a)) = (op (op a a) (op b a)) := congrArg (fun t => op t (op b a)) e442
  have e210 : (op b b) = (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) a
  have e214 : (op b b) = (op (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) (op b b)) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) (op b b))) (op b b))) = (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b a)) (op (op (op b b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e401 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b a)) := hinjR (op (op (op b b) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b)))).trans (e217.trans (congrArg (op (op (op (op b b) (op b b)) (op b a))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b))))))
  have e216 : (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) (op b b))) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) (op b b))) (op b b))) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op b b) (op b b)) a) (op (op (op b b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op (op b b) (op (op b b) (op b b))) (op b b)))) (Eq.refl (op b b)))))
  have e400 : (op (op (op b b) (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op (op (op b b) (op (op b b) (op b b))) (op b b)) _ _ ((congrArg (op (op (op (op b b) (op b b)) a)) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b)))).trans (e216.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op (op b b) (op (op b b) (op b b))) (op b b))))))
  have e445 : (op (op (op b b) (op b b)) (op b b)) = (op (op a a) a) := congr (congrArg op e442) ((e215.trans e424.symm).trans e31.symm)
  have e448 : (op (op a a) (op (op a a) (op b a))) = (op (op a a) (op (op a a) a)) := congrArg (op (op a a)) (((e447.symm.trans e401.symm).trans e400).trans e445)
  have e449 : (op (op (op a a) (op (op a a) (op b a))) (op a a)) = (op (op (op a a) (op (op a a) a)) (op a a)) := congrArg (fun t => op t (op a a)) e448
  have e450 : (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) (op b a))) (op a a))) = (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) a)) (op a a))) := congrArg (op (op (op (op a a) (op a a)) (op b b))) e449
  have e451 : (op (op (op (op (op a a) (op a a)) b) (op (op (op a a) (op (op a a) (op b a))) (op a a))) (op a a)) = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) a)) (op a a))) (op a a)) := congrArg (fun t => op t (op a a)) ((e266.symm.trans e262).trans e450)
  have e17 : a = (op (op (op (op (op a a) (op a a)) (op b b)) (op (op (op a a) (op (op a a) a)) (op a a))) (op a a)) := h a (op a a) (op b b)
  have e459 : (op (op b (op b b)) b) = (op a b) := congrArg (fun t => op t b) (((e437.trans e157).trans e451).trans e17.symm)
  have e460 : (op (op (op b b) (op b b)) (op (op b (op b b)) b)) = (op (op a a) (op a b)) := congr (congrArg op e442) e459
  have e452 : (op b (op b (op b b))) = (op b a) := congrArg (op b) (((e437.trans e157).trans e451).trans e17.symm)
  have e453 : (op (op b (op b (op b b))) b) = (op a b) := congrArg (fun t => op t b) (((e452.trans e157).trans e451).trans e17.symm)
  have e454 : (op (op (op b b) (op b b)) (op (op b (op b (op b b))) b)) = (op (op a a) (op a b)) := congr (congrArg op e442) e453
  have e461 : (op (op (op (op b b) b) (op (op b (op b b)) b)) b) = (op b b) := congrArg (fun t => op t b) ((((e364.symm.trans e360).trans e460).trans e454.symm).trans e236.symm)
  exact ((((e31.trans e424).trans e215.symm).trans e461.symm).trans e43.symm)
