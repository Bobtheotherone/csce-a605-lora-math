import Mathlib.Data.Fintype.Card

/-!
Finite-collapse part for `x = ((((y*z)*y)*(y*x))*y)*(y*y)`, written by p8/austincert.py fc v1 (G1), target run with fixed settings (austincert v1 (G1, 2026-11-20)) at 2026-11-20 13:19:39.
Method: onto translations (R) are one-to-one on a finite carrier; ground cancellative congruence closure over terms in a, b.
Search: {"level": 1, "universe": 6, "instances": 216, "truncated": false, "nodes": 714, "merges": 713, "passes": 4, "seconds": 0.01}; 54 merges used.
-/

theorem finite_collapse : ∀ (M : Type) [Finite M] (op : M → M → M),
    (∀ x y z : M, x = (op (op (op (op (op y z) y) (op y x)) y) (op y y))) → ∀ a b : M, a = b := by
  intro M inst op h a b
  have hinjR : ∀ (p0 s t : M), op s (op p0 p0) = op t (op p0 p0) → s = t := by
    intro p0
    exact (Finite.injective_iff_surjective (f := fun s => op s (op p0 p0))).mpr (fun q => ⟨_, (h q p0 q).symm⟩)
  have e11 : a = (op (op (op (op (op b (op b b)) b) (op b a)) b) (op b b)) := h a b (op b b)
  have e42 : b = (op (op (op (op (op b a) b) (op b b)) b) (op b b)) := h b b a
  have e43 : b = (op (op (op (op (op b b) b) (op b b)) b) (op b b)) := h b b b
  have e360 : (op (op (op (op b a) b) (op b b)) b) = (op (op (op (op b b) b) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op b b)) b)) (Eq.refl (op b b))).trans ((e42.symm.trans e43).trans (congrArg (op (op (op (op (op b b) b) (op b b)) b)) (Eq.refl (op b b)))))
  have e47 : b = (op (op (op (op (op b (op b b)) b) (op b b)) b) (op b b)) := h b b (op b b)
  have e356 : (op (op (op (op b a) b) (op b b)) b) = (op (op (op (op b (op b b)) b) (op b b)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op b b)) b)) (Eq.refl (op b b))).trans ((e42.symm.trans e47).trans (congrArg (op (op (op (op (op b (op b b)) b) (op b b)) b)) (Eq.refl (op b b)))))
  have e31 : a = (op (op (op (op (op (op b b) b) (op b b)) (op (op b b) a)) (op b b)) (op (op b b) (op b b))) := h a (op b b) b
  have e30 : a = (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) a)) (op b b)) (op (op b b) (op b b))) := h a (op b b) a
  have e370 : (op (op (op (op (op b b) a) (op b b)) (op (op b b) a)) (op b b)) = (op (op (op (op (op b b) b) (op b b)) (op (op b b) a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) a)) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e30.symm.trans e31).trans (congrArg (op (op (op (op (op (op b b) b) (op b b)) (op (op b b) a)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e450 : (op (op (op (op b b) a) (op b b)) (op (op b b) a)) = (op (op (op (op b b) b) (op b b)) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans (e370.trans (congrArg (op (op (op (op (op b b) b) (op b b)) (op (op b b) a))) (Eq.refl (op b b)))))
  have e35 : a = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a)) (op b b)) (op (op b b) (op b b))) := h a (op b b) (op b b)
  have e366 : (op (op (op (op (op b b) a) (op b b)) (op (op b b) a)) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) a)) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e30.symm.trans e35).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e446 : (op (op (op (op b b) a) (op b b)) (op (op b b) a)) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a)) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) a))) (Eq.refl (op b b))).trans (e366.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a))) (Eq.refl (op b b)))))
  have e210 : (op b b) = (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) a
  have e215 : (op b b) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b b)
  have e216 : (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e215).trans (congrArg (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e396 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e216.trans (congrArg (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e456 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b b)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans (e396.trans (congrArg (op (op (op (op b b) (op b b)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e466 : (op (op b b) a) = (op (op b b) (op b b)) := hinjR b _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e456.trans (congrArg (op (op (op b b) (op b b))) (Eq.refl (op b b)))))
  have e467 : (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) a)) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := congrArg (op (op (op (op b b) (op b b)) (op b b))) e466
  have e468 : (op (op (op (op (op b b) b) (op b b)) (op (op b b) a)) (op b b)) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := congrArg (fun t => op t (op b b)) ((e450.symm.trans e446).trans e467)
  have e469 : (op (op (op (op (op (op b b) b) (op b b)) (op (op b b) a)) (op b b)) (op (op b b) (op b b))) = (op (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := congrArg (fun t => op t (op (op b b) (op b b))) e468
  have e535 : (op b a) = (op b (op b b)) := congrArg (op b) ((e31.trans e469).trans e215.symm)
  have e543 : (op (op b (op b b)) b) = (op (op b a) b) := congrArg (fun t => op t b) e535.symm
  have e548 : (op (op (op b (op b b)) b) (op b b)) = (op (op (op b a) b) (op b b)) := congrArg (fun t => op t (op b b)) e543
  have e145 : (op b a) = (op (op (op (op (op a b) a) (op a (op b a))) a) (op a a)) := h (op b a) a b
  have e144 : (op b a) = (op (op (op (op (op a a) a) (op a (op b a))) a) (op a a)) := h (op b a) a a
  have e275 : (op (op (op (op a a) a) (op a (op b a))) a) = (op (op (op (op a b) a) (op a (op b a))) a) := hinjR a _ _ ((congrArg (op (op (op (op (op a a) a) (op a (op b a))) a)) (Eq.refl (op a a))).trans ((e144.symm.trans e145).trans (congrArg (op (op (op (op (op a b) a) (op a (op b a))) a)) (Eq.refl (op a a)))))
  have e532 : (op (op a a) a) = (op (op a a) (op b b)) := congrArg (op (op a a)) ((e31.trans e469).trans e215.symm)
  have e484 : (op a (op b b)) = (op (op b b) (op b b)) := congrArg (fun t => op t (op b b)) ((e31.trans e469).trans e215.symm)
  have e560 : (op a a) = (op (op b b) (op b b)) := congr (congrArg op ((e31.trans e469).trans e215.symm)) ((e31.trans e469).trans e215.symm)
  have e564 : (op (op a (op b b)) a) = (op (op a a) (op b b)) := congr (congrArg op (e484.trans e560.symm)) ((e31.trans e469).trans e215.symm)
  have e485 : (op (op a (op b b)) a) = (op (op (op b b) (op b b)) (op b b)) := congr (congrArg op e484) ((e31.trans e469).trans e215.symm)
  have e488 : (op a (op b a)) = (op (op b b) (op b a)) := congrArg (fun t => op t (op b a)) ((e31.trans e469).trans e215.symm)
  have e566 : (op (op (op a a) a) (op a (op b a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b a))) := congr (congrArg op ((e532.trans e564.symm).trans e485)) e488
  have e489 : (op (op (op a (op b b)) a) (op a (op b a))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b a))) := congr (congrArg op e485) e488
  have e214 : (op b b) = (op (op (op (op (op (op b b) (op b a)) (op b b)) (op (op b b) (op b b))) (op b b)) (op (op b b) (op b b))) := h (op b b) (op b b) (op b a)
  have e217 : (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) (op b b)) = (op (op (op (op (op b b) (op b a)) (op b b)) (op (op b b) (op b b))) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans ((e210.symm.trans e214).trans (congrArg (op (op (op (op (op (op b b) (op b a)) (op b b)) (op (op b b) (op b b))) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e397 : (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b))) = (op (op (op (op b b) (op b a)) (op b b)) (op (op b b) (op b b))) := hinjR b _ _ ((congrArg (op (op (op (op (op b b) a) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b))).trans (e217.trans (congrArg (op (op (op (op (op b b) (op b a)) (op b b)) (op (op b b) (op b b)))) (Eq.refl (op b b)))))
  have e457 : (op (op (op b b) a) (op b b)) = (op (op (op b b) (op b a)) (op b b)) := hinjR (op b b) _ _ ((congrArg (op (op (op (op b b) a) (op b b))) (Eq.refl (op (op b b) (op b b)))).trans (e397.trans (congrArg (op (op (op (op b b) (op b a)) (op b b))) (Eq.refl (op (op b b) (op b b))))))
  have e570 : (op (op b b) a) = (op (op b b) (op b a)) := hinjR b _ _ ((congrArg (op (op (op b b) a)) (Eq.refl (op b b))).trans (e457.trans (congrArg (op (op (op b b) (op b a))) (Eq.refl (op b b)))))
  have e571 : (op (op (op a (op b b)) a) (op a (op b a))) = (op (op (op a (op b b)) a) (op a a)) := congrArg (op (op (op a (op b b)) a)) (((e488.trans e570.symm).trans e466).trans e560.symm)
  have e561 : (op (op (op a (op b b)) a) (op a (op b b))) = (op (op (op a (op b b)) a) (op a a)) := congrArg (op (op (op a (op b b)) a)) (e484.trans e560.symm)
  have e486 : (op (op (op a (op b b)) a) (op a (op b b))) = (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) := congr (congrArg op e485) e484
  have e572 : (op (op (op (op a a) a) (op a (op b a))) a) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := congr (congrArg op ((((e566.trans e489.symm).trans e571).trans e561.symm).trans e486)) ((e31.trans e469).trans e215.symm)
  have e487 : (op (op (op (op a (op b b)) a) (op a (op b b))) a) = (op (op (op (op (op b b) (op b b)) (op b b)) (op (op b b) (op b b))) (op b b)) := congr (congrArg op e486) ((e31.trans e469).trans e215.symm)
  have e573 : (op (op (op (op (op a b) a) (op a (op b a))) a) (op a a)) = (op (op (op (op (op a (op b b)) a) (op a (op b b))) a) (op a a)) := congrArg (fun t => op t (op a a)) ((e275.symm.trans e572).trans e487.symm)
  have e185 : (op b b) = (op (op (op (op (op a (op b b)) a) (op a (op b b))) a) (op a a)) := h (op b b) a (op b b)
  have e574 : (op (op (op b (op b b)) b) (op b (op b b))) = (op (op (op b a) b) (op b b)) := congr (congrArg op e543) (((e535.symm.trans e145).trans e573).trans e185.symm)
  have e544 : (op (op (op b (op b b)) b) (op b (op b b))) = (op (op (op b a) b) (op b a)) := congr (congrArg op e543) e535.symm
  have e575 : (op (op (op (op b (op b b)) b) (op b b)) b) = (op (op (op (op b a) b) (op b a)) b) := congrArg (fun t => op t b) ((e548.trans e574.symm).trans e544)
  have e6 : a = (op (op (op (op (op b a) b) (op b a)) b) (op b b)) := h a b a
  have e386 : (op (op (op (op b a) b) (op b a)) b) = (op (op (op (op b (op b b)) b) (op b a)) b) := hinjR b _ _ ((congrArg (op (op (op (op (op b a) b) (op b a)) b)) (Eq.refl (op b b))).trans ((e6.symm.trans e11).trans (congrArg (op (op (op (op (op b (op b b)) b) (op b a)) b)) (Eq.refl (op b b)))))
  have e576 : (op (op (op (op (op b b) b) (op b b)) b) (op b b)) = (op (op (op (op (op b (op b b)) b) (op b a)) b) (op b b)) := congrArg (fun t => op t (op b b)) (((e360.symm.trans e356).trans e575).trans e386)
  exact ((e11.trans e576.symm).trans e43.symm)
